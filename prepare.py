"""Export only the immutable OAI import closure needed for this Lake project."""
import argparse
import hashlib
import json
import re
import shutil
from zipfile import ZipFile
import subprocess
from pathlib import Path

PIN = "0a7d702ba75db81ba09de7600adeefcd637588c1"
TREE = "af2469e86b22f8630945633eb306d60c2b5c0575"
MANIFEST = "910774d188bf2eeea62e010e4fa55f17f9b5310795d38b6fd9067143fec4fc7b"
ROOT = Path(__file__).resolve().parent
PROOFS = json.loads((ROOT / "adapt" / "proofs.json").read_bytes())
PREFIX = "OAI.NumberTheory.Transcendence."
OMEGA = PREFIX + "Deep.Absolute.PPOmegaAction"
OMEGA_SHA = "5f21f6e356de98a0829ffaedbdc5bdd422fc8cef38fbd263d593fefd0dbff9cc"
SLICE_SHA = "0ced8fea7d618af69a69493375f9629238d4c0137e413f398c7475ee359e1d9b"
PROJ = PREFIX + "Deep.Absolute.PPProjective"
PROJ_SHA = "7c10e8e9a4ec6074e0f7bb91b0e8135fe8d738f0779e6c3edb1c1e2e57075c49"
HYPER_SHA = "2147b5a09661ed798144ec64bc1dbb2561ade693bfaa695159b19c57a36c59f3"
CHART = PREFIX + "Deep.Relative.ChartModel"
CHART_SHA = "46ff6ed4372280c452203eb53698d6cd64c5210209cba528a86776879254bdcb"
CHART_SLICE_SHA = "f47bec773c9dcb46e26111fe5e29530e4b91afb7003f336174f65289c216f757"
ROOTS = {PREFIX + name for name in [
    "Proofs.CommonPeriodFields", "Proofs.EulerPi", "Proofs.ExponentialIndependence",
    "Proofs.ExponentialPi", "Proofs.GeometricPeriodFields",
    "MixedTate.Dirichlet.TrivialIndex", "Shared.PrimeLogs", "MixedTate.OneKummer",
    "MumfordTate.Example.Graded", "MumfordTate.Example.Frames", "MumfordTate.Example.Shape",
]}
IMPORT = re.compile(r"(?m)^\s*(?:(?:public|private|meta|all)\s+)*import\s+(?:(?:all|meta)\s+)*([^\s/-]+)")


def imports(source):
    return set(IMPORT.findall(source))


def write_if_new(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise RuntimeError(f"Conflicting local source: {path}")
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def factor_proof(name, data):
    """Apply an exact, zero-context unified diff without invoking a shell."""
    spec = PROOFS[name]
    if hashlib.sha256(data).hexdigest() != spec["before"]:
        raise ValueError(f"Unexpected source for {name}")
    changes = (ROOT / "adapt" / spec["patch"]).read_text(encoding="utf8").splitlines(True)
    if changes[:2] != [f"--- a/{name}\n", f"+++ b/{name}\n"]:
        raise ValueError(f"Unexpected patch headers for {name}")
    lines = data.decode("utf8").splitlines(True)
    result, pos, i = [], 0, 2
    while i < len(changes):
        m = re.fullmatch(r"@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@\n", changes[i])
        if not m:
            raise ValueError(f"Invalid patch hunk for {name}")
        old, remove, new, add = (int(x or 1) for x in m.groups())
        start = old - int(remove != 0)
        if not pos <= start <= len(lines):
            raise ValueError(f"Invalid source range for {name}")
        result.extend(lines[pos:start])
        i += 1
        if (len(result) != new - int(add != 0) or
                changes[i:i+remove] != ["-" + line for line in lines[start:start+remove]]):
            raise ValueError(f"Patch does not match {name}")
        i += remove
        for line in changes[i:i+add]:
            if not line.startswith("+"):
                raise ValueError(f"Unexpected replacement in {name}")
            result.append(line[1:])
        i += add
        pos = start + remove
    result.extend(lines[pos:])
    output = "".join(result).encode("utf8")
    if hashlib.sha256(output).hexdigest() != spec["after"]:
        raise ValueError(f"Unexpected patched source for {name}")
    return output


def omega_slice(data):
    """Remove exactly two unused declarations. Do not replace them by assumptions."""
    if hashlib.sha256(data).hexdigest() != OMEGA_SHA:
        raise ValueError("Unexpected PPOmegaAction source")
    lines = data.splitlines(keepends=True)
    # 1-based lines 68–82 and 91–97: trunc_preserves and snTruncate_zero.
    result = b"".join(lines[:67] + lines[82:90] + lines[97:])
    if hashlib.sha256(result).hexdigest() != SLICE_SHA:
        raise ValueError("Unexpected PPOmegaAction slice")
    return result


def chart_slice(data):
    """Remove the unreferenced toBundle_apply, leaving wrapped_nat and wrapped_apply intact."""
    if hashlib.sha256(data).hexdigest() != CHART_SHA:
        raise ValueError("Unexpected ChartModel source")
    lines = data.splitlines(keepends=True)
    result = b"".join(lines[:163] + lines[168:])
    if hashlib.sha256(result).hexdigest() != CHART_SLICE_SHA:
        raise ValueError("Unexpected ChartModel slice")
    return result


def projective_factor(data):
    """Factor two expensive definitional equalities at the level of sheaf theories."""
    if hashlib.sha256(data).hexdigest() != PROJ_SHA:
        raise ValueError("Unexpected PPProjective source")
    aux = (ROOT / "adapt" / "HyperView.lean.in").read_text(encoding="utf8").rstrip()
    source = data.decode("utf8").replace("def openView :", aux + "\n\ndef openView :")
    source = source.replace(
        "  Piece.view Z Y i (coeffs (ofSFT (Sp (Qpbar p))))",
        "  hyperView304 DiffSpace.deRham (spaces (ofSFT (Sp (Qpbar p)))) Z Y i",
    ).replace(
        """  view_over X Y i (openF p) (Q := coeffs (ofSFT _))
    (DMap.ofHom (SnPair.logJNat _)).coeffArrow x""",
        """  hyperView304_over DiffSpace.deRham (spaces (snF p))
    (spaces (ofSFT (Sp (Qpbar p)))) (openF p)
    (DMap.ofHom (SnPair.logJNat (Sp (Qpbar p)))).spacesMap X Y i x""",
    )
    result = source.encode("utf8")
    if hashlib.sha256(result).hexdigest() != HYPER_SHA:
        raise ValueError("Unexpected PPProjective output")
    return result


ARCHIVE = "9a572dad33987b1d9f337a0b31faf5e99bd0ba57f648889a6fa3b269e63c8664"


def export(blob, low_memory):
    todo = ROOTS.copy()
    for local in (ROOT / "FourRows").rglob("*.lean"):
        todo |= {x for x in imports(local.read_text(encoding="utf8")) if x.startswith("OAI.")}
    seen, other = {}, set()
    if blob("lean-toolchain").strip() != (ROOT / "lean-toolchain").read_bytes().strip():
        raise ValueError("toolchain")
    upstream = json.loads(blob("lake-manifest.json"))
    pins = {p["name"]: p["rev"] for p in upstream["packages"]}
    for dep in json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]:
        if pins[dep["name"]] != dep["rev"]:
            raise ValueError(f"Dependency pin differs: {dep['name']}")
    write_if_new(ROOT / "LICENSE.openai", blob("LICENSE"))
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        if not re.fullmatch(r"OAI(?:\.[^\s.\\/:]+)+", mod):
            raise ValueError(mod)
        name = mod.replace(".", "/") + ".lean"
        data = blob(name)
        seen[mod] = hashlib.sha256(data).hexdigest()
        if low_memory and mod == OMEGA:
            data = omega_slice(data)
            print("Omitted two unused declarations in", mod, SLICE_SHA)
        if low_memory and mod == PROJ:
            data = projective_factor(data)
            print("Factored hypercohomology comparison in", mod, HYPER_SHA)
        if low_memory and mod == CHART:
            data = chart_slice(data)
            print("Omitted one unused declaration in", mod, CHART_SLICE_SHA)
        if low_memory and name in PROOFS:
            data = factor_proof(name, data)
            print("Factored proof in", mod, PROOFS[name]["after"])
        write_if_new(ROOT / name, data)
        for dep in imports(data.decode("utf8")):
            if dep.startswith("OAI."):
                todo.add(dep)
            else:
                other.add(dep.split(".")[0])
    manifest = "".join(f"{seen[m]}  {m.replace('.', '/')}.lean\n" for m in sorted(seen)).encode()
    digest = hashlib.sha256(manifest).hexdigest()
    print(PIN, len(seen), sorted(other), digest)
    if digest != MANIFEST or other != {"Lean", "Mathlib"}:
        raise ValueError("Review the changed OAI import closure")
    (ROOT / "upstream.sha256").write_bytes(manifest)


def main(repo=None, low_memory=True):
    if repo is None:
        archive = ROOT / "vendor" / "openai-lean.zip"
        if hashlib.sha256(archive.read_bytes()).hexdigest() != ARCHIVE:
            raise ValueError("Bundled source digest mismatch")
        with ZipFile(archive) as z:
            export(z.read, low_memory)
        return
    git = ["git", "-C", str(repo)]
    tree = subprocess.check_output(git + ["rev-parse", PIN + "^{tree}"]).decode().strip()
    if tree != TREE:
        raise ValueError(f"Unexpected Git tree: {tree}")
    with subprocess.Popen(git + ["cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
        def blob(name):
            p.stdin.write(f"{PIN}:lean/{name}\n".encode())
            p.stdin.flush()
            header = p.stdout.readline().split()
            if len(header) != 3 or header[1] != b"blob":
                raise ValueError((name, header))
            data = p.stdout.read(int(header[2]))
            if p.stdout.read(1) != b"\n":
                raise ValueError(name)
            if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != header[0].decode():
                raise ValueError(f"Git blob mismatch: {name}")
            return data

        export(blob, low_memory)
        p.stdin.close()
        if p.wait():
            raise RuntimeError("git cat-file")


def populate_cache():
    """Relocate the auxiliary package artifacts unpacked at Mathlib's default paths."""
    subprocess.run(["lake", "exe", "cache", "get"], cwd=ROOT, check=True)
    for dep in json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]:
        if dep["name"] == "mathlib":
            continue
        package = ROOT / ".lake" / "pinned" / dep["name"]
        src = ROOT / ".lake" / "packages" / dep["name"] / ".lake" / "build"
        if src.is_dir():
            shutil.copytree(src, package / ".lake" / "build", dirs_exist_ok=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="read the pin from an openai/math Git checkout instead")
    parser.add_argument("--mathlib-cache", action="store_true", help="fetch official Mathlib cache")
    parser.add_argument("--original", action="store_true", help="use original upstream files in a separate clean checkout")
    options = parser.parse_args()
    main(options.repo, not options.original)
    if options.mathlib_cache:
        populate_cache()
