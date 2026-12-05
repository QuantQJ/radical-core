(**************************************************************************)
(*                                                                        *)
(*  RadicalCore — Radical Function Properties (Coq / MathComp)            *)
(*                                                                        *)
(*  Properties of the radical function, derived from its definition.      *)
(*                                                                        *)
(*  Verified with: Rocq 9.0.0, mathcomp 2.5.0, mathcomp-zify 1.6.0.       *)
(*                                                                        *)
(**************************************************************************)

From Stdlib Require Import Reals Lra Lia.
From mathcomp Require Import all_ssreflect.
From mathcomp Require Import zify.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* ========================================================================== *)
(* Radical Function - Defined via Prime Factorization                         *)
(* ========================================================================== *)

Definition prime_divisors (n : nat) : seq nat :=
  filter (fun p => prime p && (p %| n)) (iota 2 n).

Definition radical (n : nat) : nat :=
  if n == 0 then 0
  else \prod_(p <- prime_divisors n) p.

(* ========================================================================== *)
(* Auxiliary Lemmas                                                           *)
(* ========================================================================== *)

Lemma prime_divisors_uniq n : uniq (prime_divisors n).
Proof. by rewrite /prime_divisors filter_uniq // iota_uniq. Qed.

Lemma prime_divisors_sorted n : sorted ltn (prime_divisors n).
Proof.
by rewrite /prime_divisors (sorted_filter ltn_trans) // iota_ltn_sorted.
Qed.

(* The filter runs over `iota 2 n` = [2, ..., n.+1], so the upper bound
   is `n.+2`. *)
Lemma mem_prime_divisors n p :
  p \in prime_divisors n = (prime p) && (p %| n) && (2 <= p < n.+2).
Proof. by rewrite /prime_divisors mem_filter mem_iota andbA. Qed.

(* For positive n the range condition is implied by divisibility, giving the
   cleaner membership characterisation actually used below. *)
Lemma mem_prime_divisorsE n p :
  0 < n -> (p \in prime_divisors n) = (prime p) && (p %| n).
Proof.
move=> Hn; rewrite mem_prime_divisors andb_idr // => /andP[Hp Hd].
have Hgt1 : 1 < p by exact: prime_gt1.
have Hle : p <= n by exact: dvdn_leq.
lia.
Qed.

Lemma prime_divisors_all_prime n p :
  p \in prime_divisors n -> prime p.
Proof. by rewrite mem_prime_divisors => /andP[/andP[H _] _]. Qed.

Lemma prime_divisors_all_divide n p :
  p \in prime_divisors n -> p %| n.
Proof. by rewrite mem_prime_divisors => /andP[/andP[_ H] _]. Qed.

Lemma prime_divisors_all_pos n p :
  p \in prime_divisors n -> 0 < p.
Proof. by move=> /prime_divisors_all_prime /prime_gt0. Qed.

Lemma prime_divisors_all_gt1 n p :
  p \in prime_divisors n -> 1 < p.
Proof. by move=> /prime_divisors_all_prime /prime_gt1. Qed.

Lemma prime_divisors_0 : prime_divisors 0 = [::].
Proof. by []. Qed.

Lemma prime_divisors_1 : prime_divisors 1 = [::].
Proof. by []. Qed.

Lemma in_prime_divisors n p :
  0 < n -> prime p -> p %| n -> p \in prime_divisors n.
Proof. by move=> Hn Hp Hdiv; rewrite mem_prime_divisorsE // Hp Hdiv. Qed.

Lemma prime_divisors_prime_pow p k :
  prime p -> 0 < k -> prime_divisors (p ^ k) = [:: p].
Proof.
move=> Hp Hk.
have Hpk : 0 < p ^ k by rewrite expn_gt0 prime_gt0.
apply: (irr_sorted_eq (leT := ltn)) => //.
- exact: ltn_trans.
- exact: ltnn.
- exact: prime_divisors_sorted.
move=> q; rewrite mem_prime_divisorsE // mem_seq1.
apply/idP/idP => [/andP[Hq Hqk]|/eqP->]; last first.
  by rewrite Hp dvdn_exp // dvdnn.
move: Hqk; rewrite Euclid_dvdX // => /andP[Hqp _].
by rewrite -(dvdn_prime2 Hq Hp).
Qed.

Lemma prime_divisors_prime p : prime p -> prime_divisors p = [:: p].
Proof. by move=> Hp; rewrite -{1}(expn1 p) prime_divisors_prime_pow. Qed.

(* ========================================================================== *)
(* Core Properties - Derived                                                  *)
(* ========================================================================== *)

Theorem radical_zero : radical 0 = 0.
Proof. by []. Qed.

Theorem radical_1 : radical 1 = 1.
Proof. by rewrite /radical prime_divisors_1 big_nil. Qed.

Theorem radical_prime (p : nat) : prime p -> radical p = p.
Proof.
move=> Hp; rewrite /radical.
have-> : (p == 0) = false by have := prime_gt0 Hp; lia.
by rewrite prime_divisors_prime // big_seq1.
Qed.

(* A prime dividing a product of primes is one of them. *)
Lemma prime_dvd_prod_primes (p : nat) (s : seq nat) :
  prime p -> (forall q, q \in s -> prime q) ->
  p %| \prod_(q <- s) q -> p \in s.
Proof.
move=> Hp; elim: s => [|q s IHs] Hprimes.
  rewrite big_nil dvdn1 => /eqP Hp1.
  by move: Hp; rewrite Hp1.
have Hq : prime q by apply: Hprimes; rewrite mem_head.
rewrite big_cons Euclid_dvdM // => /orP[Hpq|Hps].
- by rewrite in_cons -(dvdn_prime2 Hp Hq) Hpq.
- rewrite in_cons; apply/orP; right.
  apply: (IHs _ Hps) => r Hr.
  by apply: Hprimes; rewrite in_cons Hr orbT.
Qed.

(* Product of distinct primes, each dividing n, divides n (Gauss induction). *)
Lemma prod_primes_div n (s : seq nat) :
  0 < n ->
  uniq s ->
  (forall p, p \in s -> prime p) ->
  (forall p, p \in s -> p %| n) ->
  \prod_(p <- s) p %| n.
Proof.
move=> Hn; elim: s => [|p s IHs].
  by move=> _ _ _; rewrite big_nil dvd1n.
move=> /= /andP[Hnotin Huniq] Hprimes Hdivs.
have Hp : prime p by apply: Hprimes; rewrite mem_head.
have Hpdiv : p %| n by apply: Hdivs; rewrite mem_head.
have Hsprimes : forall q, q \in s -> prime q.
  by move=> q Hq; apply: Hprimes; rewrite in_cons Hq orbT.
have Hsprod : \prod_(q <- s) q %| n.
  by apply: IHs => // q Hq; apply: Hdivs; rewrite in_cons Hq orbT.
have Hcoprime : coprime p (\prod_(q <- s) q).
  rewrite prime_coprime //; apply/negP => Hdivprod.
  by move/negP: Hnotin; apply; exact: prime_dvd_prod_primes Hdivprod.
by rewrite big_cons Gauss_dvd // Hpdiv Hsprod.
Qed.

Theorem radical_divides (n : nat) : 0 < n -> radical n %| n.
Proof.
move=> Hn; rewrite /radical.
have-> : (n == 0) = false by lia.
apply: prod_primes_div => //.
- exact: prime_divisors_uniq.
- exact: prime_divisors_all_prime.
- exact: prime_divisors_all_divide.
Qed.

Theorem radical_pos (n : nat) : 0 < n -> 0 < radical n.
Proof.
move=> Hn; rewrite /radical.
have-> : (n == 0) = false by lia.
rewrite big_seq_cond; apply: prodn_cond_gt0 => p.
by rewrite andbT => /prime_divisors_all_pos.
Qed.

Theorem radical_le (n : nat) : 0 < n -> radical n <= n.
Proof.
move=> Hn.
have Hdiv : radical n %| n by exact: radical_divides.
exact: dvdn_leq Hn Hdiv.
Qed.

(* A prime dividing n divides radical n. *)
Lemma dvd_radical n p : 0 < n -> prime p -> p %| n -> p %| radical n.
Proof.
move=> Hn Hp Hd; rewrite /radical.
have-> : (n == 0) = false by lia.
have Hin : p \in prime_divisors n by exact: in_prime_divisors.
rewrite (bigD1_seq p Hin (prime_divisors_uniq n)) /=.
exact: dvdn_mulr (dvdnn p).
Qed.

(* Key lemma: prime divisors of radical n equal prime divisors of n. *)
Lemma prime_divisors_radical n :
  0 < n -> prime_divisors (radical n) = prime_divisors n.
Proof.
move=> Hn.
have Hr : 0 < radical n by exact: radical_pos.
apply: (irr_sorted_eq (leT := ltn)).
- exact: ltn_trans.
- exact: ltnn.
- exact: prime_divisors_sorted.
- exact: prime_divisors_sorted.
move=> p; rewrite !mem_prime_divisorsE //.
case Hp: (prime p) => //=.
apply/idP/idP => Hd.
- exact: dvdn_trans Hd (radical_divides Hn).
- exact: dvd_radical.
Qed.

Theorem radical_idempotent (n : nat) : radical (radical n) = radical n.
Proof.
case Hn: (n == 0).
  by move/eqP: Hn => ->; rewrite !radical_zero.
have Hn0 : 0 < n by lia.
have Hr0 : 0 < radical n by exact: radical_pos.
rewrite {1}/radical.
have-> : (radical n == 0) = false by lia.
rewrite prime_divisors_radical // /radical.
by have-> : (n == 0) = false by lia.
Qed.

(* Coprime product decomposition. *)
Lemma prime_divisors_coprime_mul m n :
  0 < m -> 0 < n -> coprime m n ->
  perm_eq (prime_divisors (m * n)) (prime_divisors m ++ prime_divisors n).
Proof.
move=> Hm Hn Hcop.
have Hmn : 0 < m * n by rewrite muln_gt0 Hm.
apply: uniq_perm.
- exact: prime_divisors_uniq.
- rewrite cat_uniq !prime_divisors_uniq /= andbT.
  apply/hasPn => p Hpn.
  apply/negP => Hpm.
  have Hpp : prime p by exact: prime_divisors_all_prime Hpm.
  have Hdivm : p %| m by exact: prime_divisors_all_divide Hpm.
  have Hdivn : p %| n by exact: prime_divisors_all_divide Hpn.
  have : p %| gcdn m n by rewrite dvdn_gcd Hdivm Hdivn.
  rewrite (eqnP Hcop) dvdn1 => /eqP Hp1.
  by move: Hpp; rewrite Hp1.
- move=> p; rewrite mem_cat !mem_prime_divisorsE //.
  case Hp: (prime p) => //=.
  by rewrite Euclid_dvdM.
Qed.

Theorem radical_multiplicative (m n : nat) :
  coprime m n -> radical (m * n) = radical m * radical n.
Proof.
move=> Hcop.
case Hm: (m == 0).
  by move/eqP: Hm => ->; rewrite mul0n !radical_zero mul0n.
case Hn: (n == 0).
  by move/eqP: Hn => ->; rewrite muln0 !radical_zero muln0.
have Hm0 : 0 < m by lia.
have Hn0 : 0 < n by lia.
have Hmn : 0 < m * n by rewrite muln_gt0 Hm0.
rewrite /radical.
have-> : (m * n == 0) = false by lia.
rewrite Hm Hn.
rewrite (perm_big _ (prime_divisors_coprime_mul Hm0 Hn0 Hcop)).
by rewrite big_cat.
Qed.

Theorem radical_prime_pow (p k : nat) :
  prime p -> 0 < k -> radical (p ^ k) = p.
Proof.
move=> Hp Hk.
have Hpk : 0 < p ^ k by rewrite expn_gt0 prime_gt0.
rewrite /radical.
have-> : (p ^ k == 0) = false by lia.
by rewrite prime_divisors_prime_pow // big_seq1.
Qed.

Theorem radical_product_bound (m n : nat) :
  radical (m * n) <= radical m * radical n.
Proof.
case Hm: (m == 0).
  by move/eqP: Hm => ->; rewrite mul0n radical_zero.
case Hn: (n == 0).
  by move/eqP: Hn => ->; rewrite muln0 radical_zero muln0.
have Hm0 : 0 < m by lia.
have Hn0 : 0 < n by lia.
have Hmn : 0 < m * n by rewrite muln_gt0 Hm0.
(* radical(mn) | radical(m) * radical(n), because every prime divisor of mn
   divides m or n (Euclid), hence divides radical m or radical n. *)
have Hdiv : radical (m * n) %| radical m * radical n.
  rewrite {1}/radical.
  have-> : (m * n == 0) = false by lia.
  apply: prod_primes_div.
  - by rewrite muln_gt0 !radical_pos.
  - exact: prime_divisors_uniq.
  - exact: prime_divisors_all_prime.
  - move=> p Hp.
    have Hprime : prime p by exact: prime_divisors_all_prime Hp.
    have Hdivmn : p %| m * n by exact: prime_divisors_all_divide Hp.
    move: Hdivmn; rewrite Euclid_dvdM // => /orP[Hd|Hd].
    + by apply: dvdn_mulr; apply: dvd_radical.
    + by apply: dvdn_mull; apply: dvd_radical.
apply: dvdn_leq => //.
by rewrite muln_gt0 !radical_pos.
Qed.

(* ========================================================================== *)
(* Energy Resonance                                                           *)
(* ========================================================================== *)

(* mathcomp rebinds the %R delimiter to ring_scope, so open R_scope for the
   real-valued definitions below instead of using %R annotations. *)
Local Open Scope R_scope.

Definition energy_resonance (n : nat) : R :=
  if (n <=? 1)%nat then 0
  else INR (radical n) / ln (INR n).

Theorem energy_resonance_nonneg (n : nat) :
  (1 < n)%nat -> 0 <= energy_resonance n.
Proof.
move=> Hn.
rewrite /energy_resonance.
have-> : (n <=? 1)%nat = false by apply/Nat.leb_gt; lia.
have Hln : 0 < ln (INR n).
  rewrite -ln_1; apply: ln_increasing; first by lra.
  by apply: lt_1_INR; lia.
rewrite /Rdiv; apply: Rmult_le_pos.
- exact: pos_INR.
- by apply: Rlt_le; apply: Rinv_0_lt_compat.
Qed.

(* ========================================================================== *)
(* ABC Quality                                                                *)
(* ========================================================================== *)

Definition abc_quality (a b c : nat) : R :=
  if (radical (a * b * c) == 0)%nat then 0
  else INR c / INR (radical (a * b * c)).

Theorem abc_quality_nonneg (a b c : nat) : 0 <= abc_quality a b c.
Proof.
rewrite /abc_quality.
case: ifP => Hr; first by lra.
have Hpos : 0 < INR (radical (a * b * c)).
  by apply: lt_0_INR; lia.
rewrite /Rdiv; apply: Rmult_le_pos.
- exact: pos_INR.
- by apply: Rlt_le; apply: Rinv_0_lt_compat.
Qed.

Local Close Scope R_scope.

(* ========================================================================== *)
(* Square-Free                                                                *)
(* ========================================================================== *)

Definition square_free (n : nat) : bool := radical n == n.

Theorem radical_is_square_free (n : nat) :
  0 < n -> square_free (radical n).
Proof.
move=> Hn; rewrite /square_free.
by apply/eqP; exact: radical_idempotent.
Qed.

(* ========================================================================== *)
(* Summary                                                                    *)
(*                                                                            *)
(* All theorems above end in Qed (no Admitted, no Axiom):                     *)
(*   radical_zero, radical_1, radical_prime, radical_divides, radical_pos,    *)
(*   radical_le, radical_idempotent, radical_multiplicative,                  *)
(*   radical_prime_pow, radical_product_bound, energy_resonance_nonneg,       *)
(*   abc_quality_nonneg, radical_is_square_free                               *)
(* ========================================================================== *)
