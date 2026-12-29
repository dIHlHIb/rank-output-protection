"""Integrity and proof checks for check.py. AI-generated, no human review."""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ORDER = ("Model Trace Cone Necessary Reduce Blocks Schedule Vote "
         "Exact Complete Slices Boundary Front").split()
REPORTS = {"lower", "necessary", "Order.sufficient", "Table.fallback",
           "exactCost", "interior", "sorted_out", "Skip.close", "bridge", "fixedFront"}
NAMESPACE = "Protect"
EXTRA = {"repair.py", "fronts.json", "NOTICE.md"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sources():
    """Check every release file, including the scripts, before running tests."""
    files = {"check.py", "verify.py", "lean-toolchain", "LICENSE",
             "CHANGES.md", "GUIDE.md", "README.md", "PROOF.md"} | EXTRA
    files.update(name + ".lean" for name in ORDER)
    pending = files.copy()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        digest, _, name = line.partition("  ")
        if name not in pending:
            raise SystemExit(f"Malformed or duplicate entry in SHA256SUMS: {line}")
        pending.remove(name)
        path = ROOT / name
        if path.is_symlink() or not path.is_file() or sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Missing or changed file: {name}")
    if pending:
        raise SystemExit(f"Missing from SHA256SUMS: {sorted(pending)}")
    print("SHA256SUMS verified for", len(files), "files", flush=True)


def audit(log):
    reports = set()
    for match in re.finditer(rf"'{NAMESPACE}\.([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]"
                             r"|does not depend on any axioms)", log):
        name, axioms = match.groups()
        if axioms and set(re.split(r",\s*", axioms.strip())) - ALLOWED:
            raise SystemExit("Unexpected dependency: " + match.group())
        if name in reports:
            raise SystemExit("Duplicate axiom report: " + name)
        reports.add(name)
    if reports != REPORTS:
        raise SystemExit(f"Dependency reports differ: {reports ^ REPORTS}")


def compiler():
    lean = os.environ.get("LEAN", "lean")
    try:
        version = subprocess.check_output([lean, "--short-version"], cwd=ROOT, text=True)
    except FileNotFoundError:
        raise SystemExit("Install Lean 4.19.0 with Std and put lean on PATH or set LEAN.")
    if version.strip() != "4.19.0":
        raise SystemExit(f"Expected Lean 4.19.0, found {version.strip()}")
    return lean


def build(lean, stage, module):
    filename = module + ".lean"
    print("Checking", filename, flush=True)
    src = (ROOT / filename).read_text(encoding="utf-8")
    if re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", src):
        raise SystemExit(f"Review proof source in {filename}")
    proc = subprocess.run([lean, "-j1", "-DwarningAsError=true", "-o",
                           str(stage / (module + ".olean")), filename],
                          cwd=ROOT, env=dict(os.environ, LEAN_PATH=str(stage)),
                          encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    return proc.stdout


def proofs():
    lean = compiler()
    stage = Path(tempfile.mkdtemp(prefix=".check-", dir=ROOT))
    audit("\n".join(build(lean, stage, module) for module in ORDER))
    for module in ORDER:
        (stage / (module + ".olean")).unlink()
    stage.rmdir()
    print(f"Lean 4.19.0 verified {len(ORDER)} modules and {len(REPORTS)} axiom reports")


if __name__ == "__main__":
    sources()
    proofs()
