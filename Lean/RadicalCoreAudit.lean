import RadicalCore
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let checked := #[
    ``RadicalCore.rad,
    ``RadicalCore.rad_succ_ne_zero,
    ``RadicalCore.rad_succ_pos,
    ``RadicalCore.rad_succ_one_le,
    ``RadicalCore.primeFactors_prod_of_primes,
    ``RadicalCore.radical_divides,
    ``RadicalCore.radical_pos,
    ``RadicalCore.radical_zero,
    ``RadicalCore.radical_one,
    ``RadicalCore.radical_prime,
    ``RadicalCore.radical_multiplicative,
    ``RadicalCore.radical_idempotent,
    ``RadicalCore.radical_le,
    ``RadicalCore.radical_prime_pow,
    ``RadicalCore.radical_monotone,
    ``RadicalCore.radical_product_bound,
    ``RadicalCore.radical_correct,
    ``RadicalCore.mobius_one,
    ``RadicalCore.mobius_prime,
    ``RadicalCore.mobius_multiplicative]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in checked do
    let dependencies ← collectAxioms name
    for axiomName in dependencies do
      unless allowed.contains axiomName do
        throwError "{name} depends on unapproved axiom {axiomName}"
    logInfo m!"PASS: {name}: {dependencies}"
