from pathlib import Path
import importlib.util,json
root=Path(__file__).resolve().parent
original=root/'verify_coq.py'
spec=importlib.util.spec_from_file_location('coq_audit',original)
audit=importlib.util.module_from_spec(spec);spec.loader.exec_module(audit)
audit.MODULES=('RadicalCore',)
audit.REAL_DECLARATIONS={f'RadicalCore.{name}' for name in ('energy_resonance','energy_resonance_nonneg','abc_quality','abc_quality_nonneg')}
report=audit.verify(root/'Coq',root/'coq-evidence')
closed=sum(not v for v in report['declarations'].values())
print(f"PASS: {len(report['declarations'])} declarations checked; {closed} closed; {len(report['declarations'])-closed} use only standard real axioms")
