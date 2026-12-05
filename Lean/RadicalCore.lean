import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib
import Mathlib.Tactic

open Nat BigOperators Finset ArithmeticFunction

/-!
# Radical Core (Lean 4 / Mathlib)

The radical of a natural number, `rad n = ∏ p ∈ n.primeFactors, p`, and its
basic properties.

Everything is proved from the definition using Mathlib's `Nat.primeFactors` API.

Convention note: here `rad 0 = 1` (empty product over `Nat.primeFactors 0 = ∅`),
whereas the Coq and Isabelle developments in this repo define `radical 0 = 0`.
-/

namespace RadicalCore

/-- The radical of `n`: the product of the distinct prime factors of `n`.
Note `rad 0 = 1` and `rad 1 = 1` (empty products). -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-! ### Helper lemmas -/

lemma rad_succ_ne_zero (n : ℕ) : rad (n + 1) ≠ 0 := by
  intro h
  have hdvd : rad (n + 1) ∣ n + 1 := by
    simp [rad, Nat.prod_primeFactors_dvd]
  rw [h] at hdvd
  exact Nat.succ_ne_zero n (zero_dvd_iff.mp hdvd)

lemma rad_succ_pos (n : ℕ) : 0 < rad (n + 1) :=
  pos_iff_ne_zero.mpr (rad_succ_ne_zero n)

lemma rad_succ_one_le (n : ℕ) : 1 ≤ rad (n + 1) :=
  Nat.succ_le_of_lt (rad_succ_pos n)

lemma primeFactors_prod_of_primes (s : Finset ℕ) (h : ∀ p ∈ s, Nat.Prime p) :
    Nat.primeFactors (∏ p ∈ s, p) = s := by
  ext p
  constructor
  · intro hp
    rcases Nat.mem_primeFactors.1 hp with ⟨hp_prime, hdiv, hn⟩
    rcases hp_prime.prime.exists_mem_finset_dvd hdiv with ⟨q, hq, hpq⟩
    have hq_prime := h q hq
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
    rwa [this]
  · intro hps
    have hp := h p hps
    refine Nat.mem_primeFactors.mpr ⟨hp, Finset.dvd_prod_of_mem _ hps, ?_⟩
    exact Finset.prod_ne_zero_iff.mpr fun q hq => (h q hq).ne_zero

/-! ### Radical function theorems -/

theorem radical_divides (n : ℕ) : rad n ∣ n := by
  simp [rad, Nat.prod_primeFactors_dvd]

theorem radical_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- With this (Mathlib) convention the radical of `0` is the empty product. -/
theorem radical_zero : rad 0 = 1 := by
  simp [rad]

theorem radical_one : rad 1 = 1 := by
  simp [rad]

theorem radical_prime {p : ℕ} (hp : Nat.Prime p) : rad p = p := by
  simp [rad, hp.primeFactors]

theorem radical_multiplicative {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : Nat.Coprime m n) :
    rad (m * n) = rad m * rad n := by
  simp only [rad]
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union (Nat.Coprime.disjoint_primeFactors h)]

theorem radical_idempotent (n : ℕ) : rad (rad n) = rad n := by
  unfold rad
  rw [primeFactors_prod_of_primes (Nat.primeFactors n)
    (fun p hp => (Nat.mem_primeFactors.1 hp).1)]

theorem radical_le {n : ℕ} (hn : 0 < n) : rad n ≤ n :=
  Nat.le_of_dvd hn (radical_divides n)

theorem radical_prime_pow {p : ℕ} (k : ℕ) (hp : Nat.Prime p) (hk : k ≠ 0) : rad (p ^ k) = p := by
  simp [rad, Nat.primeFactors_prime_pow hk hp]

theorem radical_monotone {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : rad m ∣ rad n := by
  simp only [rad]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hn)

theorem radical_product_bound (m n : ℕ) : rad (m * n) ≤ rad m * rad n := by
  by_cases hm : m = 0
  · simpa [hm, radical_zero] using Nat.succ_le_of_lt (radical_pos n)
  by_cases hn : n = 0
  · simpa [hn, radical_zero] using Nat.succ_le_of_lt (radical_pos m)
  · have h_subset : Nat.primeFactors (m * n) ⊆ Nat.primeFactors m ∪ Nat.primeFactors n :=
      subset_of_eq (Nat.primeFactors_mul hm hn)
    calc
      rad (m * n) = ∏ p ∈ Nat.primeFactors (m * n), p := rfl
      _ ≤ ∏ p ∈ Nat.primeFactors m ∪ Nat.primeFactors n, p :=
          Finset.prod_le_prod_of_subset_of_one_le h_subset
            (fun p hp _ => ((Finset.mem_union.mp hp).elim
              (fun h => Nat.prime_of_mem_primeFactors h)
              (fun h => Nat.prime_of_mem_primeFactors h)).one_lt.le)
      _ = (∏ p ∈ Nat.primeFactors m, p) * (∏ p ∈ Nat.primeFactors n \ Nat.primeFactors m, p) := by
          rw [← Finset.union_sdiff_self_eq_union, Finset.prod_union Finset.disjoint_sdiff]
      _ ≤ (∏ p ∈ Nat.primeFactors m, p) * (∏ p ∈ Nat.primeFactors n, p) :=
          Nat.mul_le_mul_left _ (Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset
            (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le))
      _ = rad m * rad n := rfl

/-- A prime divides `rad n` iff it divides `n` (for `n ≠ 0`). -/
theorem radical_correct {n : ℕ} (hn : n ≠ 0) {p : ℕ} (hp : Nat.Prime p) : p ∣ rad n ↔ p ∣ n := by
  constructor
  · intro h
    exact Nat.dvd_trans h (radical_divides n)
  · intro h
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)

/-! ### Möbius function restatements

These are thin wrappers over Mathlib's `ArithmeticFunction.moebius` results,
included for convenience. -/

theorem mobius_one : moebius 1 = 1 :=
  ArithmeticFunction.moebius_apply_one

theorem mobius_prime {p : ℕ} (hp : Nat.Prime p) : moebius p = -1 :=
  ArithmeticFunction.moebius_apply_prime hp

theorem mobius_multiplicative {m n : ℕ} (h : Nat.Coprime m n) :
    moebius (m * n) = moebius m * moebius n :=
  IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius h

end RadicalCore
