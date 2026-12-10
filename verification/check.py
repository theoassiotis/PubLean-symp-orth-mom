"""Validate the symplectic and orthogonal source snapshot without running Lean."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
from lean_lex import spans, token_hash, self_test

if not __debug__:
    raise SystemExit("Run without Python optimization.")
ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def load(name):
    return json.loads((ROOT / name).read_text())


def validate():
    self_test()
    expected = {}
    for line in (ROOT / "verification/files.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        assert re.fullmatch("[0-9a-f]{64}", digest)
        path = ROOT / name
        assert path.resolve().is_relative_to(ROOT)
        assert path.is_file() and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    ignored = {".git", ".lake", "__pycache__"}
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")
              if p.is_file() and not ignored.intersection(p.relative_to(ROOT).parts)}
    assert actual == set(expected) | {"verification/files.sha256"}, actual ^ set(expected)
    assert not (ROOT / ".github").exists()
    source = load("verification/source.json")
    assert (ROOT / "lean-toolchain").read_text().strip() == source["lean"]
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    lock = load("lake-manifest.json")
    assert lock["packages"] == source["external_packages"]
    assert config["defaultTargets"] == ["BaileyKeating"]
    assert len(config["require"]) == 1
    assert config["require"][0]["name"] == "mathlib"
    for package in lock["packages"]:
        assert package["type"] == "git"
        assert re.fullmatch("[0-9a-f]{40}", package["rev"])
        assert package["url"].split("/")[3] in {"leanprover", "leanprover-community"}
    mathlib = next(p for p in lock["packages"] if p["name"] == "mathlib")
    assert config["require"][0]["rev"] == mathlib["rev"]
    sources = load("verification/lean-sources.json")
    assert set(sources) == {x for x in actual if x.endswith(".lean")}
    holes = []
    for name, record in sources.items():
        text = (ROOT / name).read_text()
        assert token_hash(text) == record["executable_token_sha256"], name
        assert hashlib.sha256(text.encode()).hexdigest() == record["sha256"], name
        for kind, word in spans(text):
            if kind == "identifier" and word in {"sorry", "admit", "axiom"}:
                holes.append((name, word))
    assert len(holes) == 12
    assert all(name in {"comparators/Challenge.lean", "comparators/CorrectedOrthogonal/Challenge.lean"}
               and word == "sorry" for name, word in holes), holes
    identity = hashlib.sha256("".join(
        name + " " + record["executable_token_sha256"] + "\n"
        for name, record in sorted(sources.items())
        if name == "BaileyKeating.lean" or name.startswith(("BaileyKeating/", "comparators/"))
    ).encode()).hexdigest()
    assert identity == source["mathematical_source_sha256"]
    ledger = load("verification/statements.json")
    assert len(ledger["statements"]) == 12
    configured = []
    for dirname in ("comparators", "comparators/CorrectedOrthogonal"):
        comparator = load(dirname + "/comparator.json")
        configured += comparator["theorem_names"]
        assert set(comparator["permitted_axioms"]) == ALLOWED_AXIOMS
        assert not comparator.get("definition_names")
    assert set(configured) == {entry["declaration"] for entry in ledger["statements"]}
    for entry in ledger["statements"]:
        name = entry["declaration"].split(".")[-1]
        for rel in (entry["solution"], entry["solution"].replace("Solution.lean", "Challenge.lean")):
            text = (ROOT / rel).read_text()
            start = re.search(r"(?m)^theorem " + name + r"\b", text).start()
            end = text.index(":= by", start)
            assert token_hash(text[start:end].rstrip()) == entry["signature_token_sha256"], name
        assert entry["external_mathematical_hypotheses"] == []
    for entry in ledger["definitions"]:
        assert token_hash((ROOT / entry["module"]).read_text()) == entry["executable_token_sha256"]
    # Resolve the local import graph, including both opt-in comparator bundles.
    modules = {}
    for rel in sources:
        if rel.startswith("BaileyKeating"):
            modules[rel[:-5].replace("/", ".")] = rel
        elif rel.startswith("comparators/"):
            modules[rel[len("comparators/"):-5].replace("/", ".")] = rel
    for rel in sources:
        for imported in re.findall(r"^import ([^\s]+)", (ROOT / rel).read_text(), re.M):
            assert imported.startswith(("Mathlib", "Lean", "Init", "Std")) or imported in modules, (rel, imported)
    # Every production module is reachable from the ordinary root.
    pending, seen = ["BaileyKeating"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        pending += [name for name in re.findall(r"^import ([^\s]+)", (ROOT / modules[module]).read_text(), re.M)
                    if name in modules]
    assert {name for name in modules if name.startswith("BaileyKeating")} <= seen
    for path in ROOT.rglob("*.md"):
        if ignored.intersection(path.relative_to(ROOT).parts):
            continue
        for link in re.findall(r"\]\(([^)]+)\)", path.read_text()):
            if "://" in link or link.startswith("#"):
                continue
            target = (path.parent / link.split("#")[0]).resolve()
            assert target.is_relative_to(ROOT) and target.exists(), (path.name, link)
    print(f"PASS: {len(expected)} file hashes; {len(sources)} Lean source contracts; 12 statement interfaces.")
    print("PASS: exact public pins; complete production imports; isolated challenge placeholders; local documentation links.")


def check_axioms(path):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", Path(path).read_text(), re.S)
    expected = {entry["declaration"] for entry in load("verification/statements.json")["statements"]}
    found = set()
    for name, raw in reports:
        assert {word.strip() for word in raw.split(",") if word.strip()} <= ALLOWED_AXIOMS
        found.add(name)
    assert expected <= found
    print("PASS: all twelve axiom reports use permitted axioms.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--axiom-log")
    options = parser.parse_args()
    validate()
    if options.axiom_log:
        check_axioms(options.axiom_log)
