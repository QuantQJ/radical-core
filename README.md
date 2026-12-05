# radical-core

Formal proofs of basic properties of the radical function
`rad(n) = product of the distinct prime factors of n`, in three proof
assistants: Lean 4 (Mathlib), Rocq (MathComp) and Isabelle/HOL.

Author: James C. Kerr. Prepared with the assistance of Claude (Anthropic).

## Contents

| File | Prover | Declarations | Check |
|---|---|---|---|
| `Lean/RadicalCore.lean` | Lean 4.35.0, Mathlib `56a0058` | 19 theorems and lemmas | compiles; every declaration depends only on `propext`, `Classical.choice`, `Quot.sound` (`lean-build.log`) |
| `Coq/RadicalCore.v` | Rocq 9.0.0, MathComp 2.5.0, mathcomp-zify 1.6.0 | 36 audited declarations | compiles and passes `coqchk`; 32 are closed under the global context, 4 real-valued ones use only the standard-library axioms for `R` (`coq-evidence/`) |
| `Isabelle/RadicalCore.thy` | Isabelle2025-2, HOL-Number_Theory | 19 theorems and lemmas | session builds; no `sorry`, `oops` or `axiomatization`; oracle check in `RadicalCoreAudit.thy` (`isabelle-build.log`) |

## Results (all three provers)

- `radical 1 = 1`; `radical p = p` and `radical (p^k) = p` for prime `p`, `k > 0`
- `radical n ∣ n`, `radical n ≤ n` and `radical n > 0` for `n > 0`
- idempotence: `radical (radical n) = radical n`
- multiplicativity: `coprime m n → radical (m·n) = radical m · radical n`
- product bound: `radical (m·n) ≤ radical m · radical n`

Lean also has `radical_monotone` (`m ∣ n → rad m ∣ rad n`), `radical_correct`
(`p ∣ rad n ↔ p ∣ n` for prime `p`) and three Möbius-function statements that wrap
Mathlib's API. Rocq and Isabelle also have `radical_is_square_free` and the
nonnegativity of two real-valued quantities built from the radical.

Convention: the Lean file uses Mathlib's `Nat.primeFactors`, so `rad 0 = 1`;
the Rocq and Isabelle files define `radical 0 = 0`. The three developments are
parallel formalizations of the same statements. These are standard results of
elementary number theory.

## Rebuild

```sh
lake exe cache get && lake build                       # Lean
opam exec --switch rocq -- python3 check_coq.py        # Rocq (or: python3 check_coq.py)
isabelle build -c -D Isabelle                          # Isabelle
```

## License

Apache-2.0.
