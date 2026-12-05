#!/usr/bin/env python3
"""Compile the concrete radical chain in isolation and audit its assumptions.

Run with coqc and coqchk from the intended opam environment on PATH:
  opam exec --switch rocq -- python3 formal_proofs/verify_coq.py

Only these four modules are trusted inputs. Other legacy/exploratory modules
are deliberately excluded. No pre-existing .vo files are used.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

MODULES = (
    "mathematical_properties_derived",
    "radical_extensions_P14_P18",
    "radical_bridge",
    "LegacyAssumptionCounterexamples",
)
# The standard real construction is classical. Only real-valued definitions
# and results may depend on this explicit allowlist; arithmetic must be closed.
REAL_DECLARATIONS = {
    "mathematical_properties_derived.energy_resonance",
    "mathematical_properties_derived.energy_resonance_nonneg",
    "mathematical_properties_derived.abc_quality",
    "mathematical_properties_derived.abc_quality_nonneg",
    "LegacyAssumptionCounterexamples.legacy_sum_assumptions_inconsistent",
}
REAL_AXIOMS = {
    "ClassicalDedekindReals.sig_not_dec",
    "ClassicalDedekindReals.sig_forall_dec",
    "FunctionalExtensionality.functional_extensionality_dep",
    "Classical_Prop.classic",
}
# Read declarations from compiler-generated .glob records rather than source
# regexes: Local/attributed/inline proofs and alternate theorem keywords must
# receive the same audit. Unsupported record kinds/scopes fail closed.
IDENTIFIER = r"[A-Za-z_][\w']*"


def compiled_declarations(module: str, glob: str) -> list[str]:
    names = []
    for line in glob.splitlines():
        if line.startswith(("DIGEST ", "F", "R", "binder ")) or not line:
            continue
        match = re.fullmatch(r"(\w+) (\d+:\d+) (\S+) (\S+)", line)
        if not match:
            raise ValueError(f"Unrecognized compiler inventory record: {line}")
        kind, _, scope, name = match.groups()
        if kind not in {"def", "prf"} or scope != "<>":
            raise ValueError(f"Unsupported declaration inventory record: {line}")
        if not re.fullmatch(IDENTIFIER, name):
            raise ValueError(f"Unsupported declaration identifier: {name}")
        names.append(f"{module}.{name}")
    if not names or len(names) != len(set(names)):
        raise ValueError(f"Empty or duplicate declaration inventory in {module}")
    return names


def strip_comments(source: str) -> str:
    """Handle nested Coq comments without merging adjacent tokens."""
    depth, index, result = 0, 0, []
    while index < len(source):
        pair = source[index:index + 2]
        if pair == "(*":
            depth += 1
            result.append("  ")
            index += 2
        elif pair == "*)" and depth:
            depth -= 1
            result.append("  ")
            index += 2
        else:
            char = source[index]
            result.append(char if not depth or char == "\n" else " ")
            index += 1
    if depth:
        raise ValueError("Unterminated Coq comment")
    return "".join(result)


def assumptions(text: str) -> set[str]:
    if text.strip() == "Closed under the global context":
        return set()
    if not text.startswith("Axioms:\n"):
        raise ValueError(f"Unexpected Print Assumptions output: {text}")
    names = set()
    for line in text.splitlines()[1:]:
        if not line or line[0].isspace():
            continue
        # Coq may put the colon/type on the following indented line.
        match = re.fullmatch(rf"({IDENTIFIER}(?:\.{IDENTIFIER})*)(?:\s*:.*)?", line)
        if not match:
            raise ValueError(f"Unparsed assumption entry: {line}")
        names.add(match.group(1))
    if not names:
        raise ValueError(f"No axiom names found in output: {text}")
    return names


def verify(proof_dir: Path, output_dir: Path) -> dict:
    output_dir.mkdir(parents=True, exist_ok=True)
    report = {"status": "failed", "source_sha256": {}, "declarations": {}}
    report_path = output_dir / "report.json"
    # Replace any old passing report before attempting this run.
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    log_path = output_dir / "build.log"
    with tempfile.TemporaryDirectory(prefix="radical-coq-") as temp, log_path.open("w") as log:
        temp_dir = Path(temp)

        def run(*command: str) -> str:
            log.write("$ " + " ".join(command) + "\n")
            log.flush()
            result = subprocess.run(command, cwd=temp_dir, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log.write(result.stdout)
            log.flush()
            if result.returncode:
                raise RuntimeError(f"{' '.join(command)} failed ({result.returncode}); see {log_path}")
            return result.stdout

        report["compiler"] = run("coqc", "--version").strip()
        declarations = []
        for module in MODULES:
            source = (proof_dir / f"{module}.v").read_bytes()
            report["source_sha256"][module] = hashlib.sha256(source).hexdigest()
            clean = strip_comments(source.decode("utf-8"))
            if re.search(r"\b(?:Axioms?|Parameters?|Admitted|admit)\b", clean):
                raise ValueError(f"Unproved declaration/tactic in {module}")
            (temp_dir / f"{module}.v").write_bytes(source)
            run("coqc", f"{module}.v")
            declarations.extend(compiled_declarations(
                module, (temp_dir / f"{module}.glob").read_text()))


        # Redirect captures each declaration separately, avoiding ambiguous
        # boundaries in multi-line types printed by Print Assumptions.
        audit = [f"Require Import {' '.join(MODULES)}."]
        for index, name in enumerate(declarations):
            audit.append(f'Redirect "assumptions_{index}" Print Assumptions {name}.')
        (temp_dir / "AssumptionAudit.v").write_text("\n".join(audit) + "\n")
        run("coqc", "AssumptionAudit.v")
        assumption_dir = output_dir / "assumptions"
        assumption_dir.mkdir(exist_ok=True)
        for index, name in enumerate(declarations):
            path = temp_dir / f"assumptions_{index}.out"
            found = assumptions(path.read_text())
            allowed = REAL_AXIOMS if name in REAL_DECLARATIONS else set()
            if found - allowed:
                raise ValueError(f"Unapproved assumptions in {name}: {sorted(found - allowed)}")
            report["declarations"][name] = sorted(found)
            shutil.copyfile(path, assumption_dir / f"{name}.txt")
        # Recheck serialized proof objects and their imported dependencies.
        run("coqchk", "-silent", *MODULES)
    report["status"] = "passed"
    report_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof-dir", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--output-dir", type=Path, default=Path("coq-verification-results"))
    args = parser.parse_args()
    report = verify(args.proof_dir.resolve(), args.output_dir.resolve())
    closed = sum(not axioms for axioms in report["declarations"].values())
    print(f"PASS: {len(MODULES)} modules compiled and kernel-checked; "
          f"{len(report['declarations'])} declarations audited "
          f"({closed} closed; {len(report['declarations']) - closed} use only allowed standard real axioms).")
    print(f"Evidence: {args.output_dir.resolve() / 'report.json'}")


if __name__ == "__main__":
    main()
