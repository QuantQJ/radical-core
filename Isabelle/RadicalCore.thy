theory RadicalCore
  imports
    "HOL-Number_Theory.Number_Theory"
    "HOL-Computational_Algebra.Primes"
begin

text \<open>
  RadicalCore --- Radical Function Properties (Isabelle/HOL)

  Properties of the radical function, derived from its definition.

  Machine-checked with Isabelle2025-2 (session parent HOL-Number_Theory).
  This file contains no \<open>sorry\<close>, no \<open>oops\<close>, and no \<open>axiomatization\<close>.
\<close>

section \<open>Radical Function Definition\<close>

text \<open>
  The radical of n is the product of distinct prime divisors.
  For n = 0, we define radical 0 = 0.
\<close>

definition prime_divisors :: "nat \<Rightarrow> nat set" where
  "prime_divisors n = {p. prime p \<and> p dvd n}"

definition radical :: "nat \<Rightarrow> nat" where
  "radical n = (if n = 0 then 0 else \<Prod>(prime_divisors n))"

section \<open>Auxiliary Lemmas\<close>

lemma prime_divisors_finite: assumes "n > 0" shows "finite (prime_divisors n)"
proof -
  from assms have "finite {d. d dvd n}" by simp
  moreover have "prime_divisors n \<subseteq> {d. d dvd n}"
    unfolding prime_divisors_def by auto
  ultimately show ?thesis by (rule rev_finite_subset)
qed

lemma prime_divisors_subset_divisors: "prime_divisors n \<subseteq> {d. d dvd n}"
  unfolding prime_divisors_def by auto

lemma prime_divisors_bounded: "n > 0 \<Longrightarrow> \<forall>p \<in> prime_divisors n. p \<le> n"
  unfolding prime_divisors_def by (auto intro: dvd_imp_le)

lemma prime_divisors_1: "prime_divisors 1 = {}"
  unfolding prime_divisors_def
  using prime_nat_iff by auto

lemma prime_in_divisors: "prime p \<Longrightarrow> p dvd n \<Longrightarrow> n > 0 \<Longrightarrow> p \<in> prime_divisors n"
  unfolding prime_divisors_def by auto

section \<open>Core Properties - Derived\<close>

subsection \<open>Radical of 0\<close>

theorem radical_zero [simp]: "radical 0 = 0"
  unfolding radical_def by simp

subsection \<open>Radical of 1\<close>

theorem radical_1 [simp]: "radical 1 = 1"
proof -
  have "prime_divisors 1 = {}" by (rule prime_divisors_1)
  then show ?thesis unfolding radical_def by simp
qed

subsection \<open>Radical of Prime\<close>

theorem radical_prime: "prime p \<Longrightarrow> radical p = p"
proof -
  assume hp: "prime p"
  hence "p > 0" using prime_gt_0_nat by auto
  have "prime_divisors p = {p}"
  proof
    show "{p} \<subseteq> prime_divisors p"
      using hp unfolding prime_divisors_def by auto
  next
    show "prime_divisors p \<subseteq> {p}"
    proof
      fix q assume "q \<in> prime_divisors p"
      then have "prime q" and "q dvd p" unfolding prime_divisors_def by auto
      with hp show "q \<in> {p}" using primes_dvd_imp_eq by auto
    qed
  qed
  then show "radical p = p"
    unfolding radical_def using \<open>p > 0\<close> by simp
qed

subsection \<open>Radical Divides Argument\<close>

text \<open>
  Gauss-style induction: a finite set of distinct primes, each dividing n,
  has product dividing n.
\<close>

lemma prod_primes_dvd:
  fixes n :: nat
  assumes "finite S"
      and "\<And>p. p \<in> S \<Longrightarrow> prime p"
      and "\<And>p. p \<in> S \<Longrightarrow> p dvd n"
  shows "\<Prod>S dvd n"
  using assms
proof (induction S)
  case empty
  then show ?case by simp
next
  case (insert p S)
  have hp: "prime p" using insert.prems by auto
  have hpd: "p dvd n" using insert.prems by auto
  have hSd: "\<Prod>S dvd n" using insert by auto
  have "coprime p (\<Prod>S)"
  proof (rule prod_coprime_right)
    fix q assume hq: "q \<in> S"
    then have "prime q" using insert.prems by auto
    moreover have "p \<noteq> q" using insert.hyps hq by auto
    ultimately show "coprime p q" by (rule primes_coprime[OF hp])
  qed
  then have "p * \<Prod>S dvd n" using hpd hSd by (rule divides_mult[rotated 2])
  then show ?case using insert.hyps by simp
qed

theorem radical_divides: "n > 0 \<Longrightarrow> radical n dvd n"
proof -
  assume hn: "n > 0"
  have fin: "finite (prime_divisors n)" using prime_divisors_finite[OF hn] .
  have "\<Prod>(prime_divisors n) dvd n"
    by (rule prod_primes_dvd[OF fin]) (auto simp: prime_divisors_def)
  then show "radical n dvd n"
    unfolding radical_def using hn by simp
qed

subsection \<open>Radical Positivity\<close>

theorem radical_pos: "n > 0 \<Longrightarrow> radical n > 0"
proof -
  assume hn: "n > 0"
  have fin: "finite (prime_divisors n)" using prime_divisors_finite[OF hn] .
  have "\<forall>p \<in> prime_divisors n. p > 0"
    unfolding prime_divisors_def using prime_gt_0_nat by auto
  then have "\<Prod>(prime_divisors n) > 0"
    by (intro prod_pos) auto
  then show "radical n > 0"
    unfolding radical_def using hn by simp
qed

subsection \<open>Radical Upper Bound\<close>

theorem radical_le: assumes hn: "n > 0" shows "radical n \<le> n"
  using radical_divides[OF hn] hn by (rule dvd_imp_le)

subsection \<open>Radical Idempotence\<close>

text \<open>
  The radical of the radical equals the radical.
  This follows because radical(n) is square-free (product of distinct primes).
\<close>

theorem radical_idempotent: "radical (radical n) = radical n"
proof (cases "n = 0")
  case True
  then show ?thesis by simp
next
  case False
  then have hn: "n > 0" by simp
  have hr: "radical n > 0" using radical_pos[OF hn] .

  text \<open>Key insight: prime_divisors(radical n) = prime_divisors(n)\<close>
  have eq: "prime_divisors (radical n) = prime_divisors n"
  proof
    show "prime_divisors (radical n) \<subseteq> prime_divisors n"
    proof
      fix p assume "p \<in> prime_divisors (radical n)"
      then have "prime p" and "p dvd radical n"
        unfolding prime_divisors_def by auto
      then have "p dvd n" using radical_divides[OF hn] dvd_trans by blast
      with \<open>prime p\<close> show "p \<in> prime_divisors n"
        unfolding prime_divisors_def by auto
    qed
  next
    show "prime_divisors n \<subseteq> prime_divisors (radical n)"
    proof
      fix p assume hp: "p \<in> prime_divisors n"
      then have "prime p" and "p dvd n" unfolding prime_divisors_def by auto
      have fin: "finite (prime_divisors n)" using prime_divisors_finite[OF hn] .
      have "p dvd \<Prod>(prime_divisors n)"
        using dvd_prodI[OF fin hp] by simp
      then have "p dvd radical n"
        unfolding radical_def using hn by simp
      with \<open>prime p\<close> show "p \<in> prime_divisors (radical n)"
        unfolding prime_divisors_def by auto
    qed
  qed

  have "radical (radical n) = \<Prod>(prime_divisors (radical n))"
    using hr hn by (simp add: radical_def)
  also have "... = \<Prod>(prime_divisors n)" using eq by simp
  also have "... = radical n"
    unfolding radical_def using hn by simp
  finally show ?thesis .
qed

subsection \<open>Radical Multiplicativity for Coprimes\<close>

theorem radical_multiplicative:
  assumes "coprime m n"
  shows "radical (m * n) = radical m * radical n"
proof (cases "m = 0 \<or> n = 0")
  case True
  then show ?thesis by auto
next
  case False
  then have hm: "m > 0" and hn: "n > 0" by auto
  then have hmn: "m * n > 0" by auto

  have fin_m: "finite (prime_divisors m)" using prime_divisors_finite[OF hm] .
  have fin_n: "finite (prime_divisors n)" using prime_divisors_finite[OF hn] .

  text \<open>For coprimes, prime divisors partition\<close>
  have disj: "prime_divisors m \<inter> prime_divisors n = {}"
  proof (rule ccontr)
    assume "\<not> prime_divisors m \<inter> prime_divisors n = {}"
    then obtain p where "p \<in> prime_divisors m" and "p \<in> prime_divisors n" by auto
    then have "p dvd m" and "p dvd n" and "prime p"
      unfolding prime_divisors_def by auto
    then have "is_unit p"
      using assms coprime_common_divisor by blast
    with \<open>prime p\<close> show False using prime_nat_iff by auto
  qed

  have union: "prime_divisors (m * n) = prime_divisors m \<union> prime_divisors n"
  proof
    show "prime_divisors (m * n) \<subseteq> prime_divisors m \<union> prime_divisors n"
    proof
      fix p assume "p \<in> prime_divisors (m * n)"
      then have "prime p" and "p dvd m * n" unfolding prime_divisors_def by auto
      then have "p dvd m \<or> p dvd n" using prime_dvd_mult_nat by blast
      with \<open>prime p\<close> show "p \<in> prime_divisors m \<union> prime_divisors n"
        unfolding prime_divisors_def by auto
    qed
  next
    show "prime_divisors m \<union> prime_divisors n \<subseteq> prime_divisors (m * n)"
    proof
      fix p assume "p \<in> prime_divisors m \<union> prime_divisors n"
      then have "prime p" and "p dvd m \<or> p dvd n" unfolding prime_divisors_def by auto
      then have "p dvd m * n" by auto
      with \<open>prime p\<close> show "p \<in> prime_divisors (m * n)"
        unfolding prime_divisors_def using hmn by auto
    qed
  qed

  have "\<Prod>(prime_divisors (m * n)) = \<Prod>(prime_divisors m \<union> prime_divisors n)"
    using union by simp
  also have "... = \<Prod>(prime_divisors m) * \<Prod>(prime_divisors n)"
    using prod.union_disjoint[OF fin_m fin_n disj] by simp
  finally show "radical (m * n) = radical m * radical n"
    unfolding radical_def using hm hn hmn by simp
qed

subsection \<open>Radical of Prime Power\<close>

theorem radical_prime_pow: "prime p \<Longrightarrow> k > 0 \<Longrightarrow> radical (p ^ k) = p"
proof -
  assume hp: "prime p" and hk: "k > 0"
  have hpk: "p ^ k > 0" using prime_gt_0_nat[OF hp] by simp

  have "prime_divisors (p ^ k) = {p}"
  proof
    show "{p} \<subseteq> prime_divisors (p ^ k)"
      using hp hk unfolding prime_divisors_def by auto
  next
    show "prime_divisors (p ^ k) \<subseteq> {p}"
    proof
      fix q assume "q \<in> prime_divisors (p ^ k)"
      then have "prime q" and "q dvd p ^ k" unfolding prime_divisors_def by auto
      then have "q dvd p" using prime_dvd_power_nat[OF \<open>prime q\<close>] by auto
      with hp \<open>prime q\<close> show "q \<in> {p}" using primes_dvd_imp_eq by auto
    qed
  qed
  then show "radical (p ^ k) = p"
    unfolding radical_def using hpk by simp
qed

subsection \<open>Radical Product Bound\<close>

text \<open>
  The two steps below use divisibility of products over subsets plus positivity.
\<close>

theorem radical_product_bound: "radical (m * n) \<le> radical m * radical n"
proof (cases "m = 0 \<or> n = 0")
  case True
  then show ?thesis by auto
next
  case False
  then have hm: "m > 0" and hn: "n > 0" by auto
  then have hmn: "m * n > 0" by auto

  have fin_m: "finite (prime_divisors m)" using prime_divisors_finite[OF hm] .
  have fin_n: "finite (prime_divisors n)" using prime_divisors_finite[OF hn] .
  have fin_un: "finite (prime_divisors m \<union> prime_divisors n)"
    using fin_m fin_n by simp

  have sub: "prime_divisors (m * n) \<subseteq> prime_divisors m \<union> prime_divisors n"
  proof
    fix p assume "p \<in> prime_divisors (m * n)"
    then have "prime p" and "p dvd m * n" unfolding prime_divisors_def by auto
    then have "p dvd m \<or> p dvd n" using prime_dvd_mult_nat by blast
    with \<open>prime p\<close> show "p \<in> prime_divisors m \<union> prime_divisors n"
      unfolding prime_divisors_def by auto
  qed

  have pos_m: "\<Prod>(prime_divisors m) > 0"
    using fin_m unfolding prime_divisors_def
    by (intro prod_pos) (auto intro: prime_gt_0_nat)
  have pos_n: "\<Prod>(prime_divisors n) > 0"
    using fin_n unfolding prime_divisors_def
    by (intro prod_pos) (auto intro: prime_gt_0_nat)
  have pos_un: "\<Prod>(prime_divisors m \<union> prime_divisors n) > 0"
    using fin_un unfolding prime_divisors_def
    by (intro prod_pos) (auto intro: prime_gt_0_nat)

  text \<open>Step 1: product over subset divides, hence bounds.\<close>
  have "\<Prod>(prime_divisors (m * n)) dvd \<Prod>(prime_divisors m \<union> prime_divisors n)"
    by (rule prod_dvd_prod_subset[OF fin_un sub])
  then have step1:
    "\<Prod>(prime_divisors (m * n)) \<le> \<Prod>(prime_divisors m \<union> prime_divisors n)"
    using pos_un dvd_imp_le by blast

  text \<open>Step 2: product over a union is at most the product of
        the products.\<close>
  have decomp: "prime_divisors m \<union> prime_divisors n =
                prime_divisors m \<union> (prime_divisors n - prime_divisors m)"
    by auto
  have fin_d: "finite (prime_divisors n - prime_divisors m)" using fin_n by simp
  have disj: "prime_divisors m \<inter> (prime_divisors n - prime_divisors m) = {}"
    by auto
  have "\<Prod>(prime_divisors m \<union> prime_divisors n) =
        \<Prod>(prime_divisors m) * \<Prod>(prime_divisors n - prime_divisors m)"
    by (subst decomp) (rule prod.union_disjoint[OF fin_m fin_d disj])
  also have "... \<le> \<Prod>(prime_divisors m) * \<Prod>(prime_divisors n)"
  proof -
    have "\<Prod>(prime_divisors n - prime_divisors m) dvd \<Prod>(prime_divisors n)"
      by (rule prod_dvd_prod_subset[OF fin_n]) auto
    then have "\<Prod>(prime_divisors n - prime_divisors m) \<le> \<Prod>(prime_divisors n)"
      using pos_n dvd_imp_le by blast
    then show ?thesis by (rule mult_le_mono2)
  qed
  finally have step2:
    "\<Prod>(prime_divisors m \<union> prime_divisors n) \<le>
     \<Prod>(prime_divisors m) * \<Prod>(prime_divisors n)" .

  from step1 step2
  have "\<Prod>(prime_divisors (m * n)) \<le> \<Prod>(prime_divisors m) * \<Prod>(prime_divisors n)"
    by (rule order_trans)
  then show "radical (m * n) \<le> radical m * radical n"
    unfolding radical_def using hm hn hmn by simp
qed

section \<open>Energy Resonance\<close>

definition energy_resonance :: "nat \<Rightarrow> real" where
  "energy_resonance n = (if n \<le> 1 then 0 else real (radical n) / ln (real n))"

theorem energy_resonance_nonneg: "energy_resonance n \<ge> 0"
proof (cases "n \<le> 1")
  case True
  then show ?thesis unfolding energy_resonance_def by simp
next
  case False
  then have "n > 1" by simp
  then have "real n > 1" by simp
  then have "ln (real n) > 0" using ln_gt_zero by simp
  moreover have "radical n > 0" using radical_pos \<open>n > 1\<close> by simp
  ultimately show ?thesis unfolding energy_resonance_def using False
    by (simp add: divide_nonneg_pos)
qed

section \<open>ABC Quality\<close>

definition abc_quality :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "abc_quality a b c = (if radical (a * b * c) = 0 then 0
                        else real c / real (radical (a * b * c)))"

theorem abc_quality_nonneg: "abc_quality a b c \<ge> 0"
  unfolding abc_quality_def by (simp add: divide_nonneg_nonneg)

section \<open>Square-Free\<close>

definition square_free :: "nat \<Rightarrow> bool" where
  "square_free n = (radical n = n)"

theorem radical_is_square_free: "n > 0 \<Longrightarrow> square_free (radical n)"
  unfolding square_free_def using radical_idempotent by simp

text \<open>
  Summary - all properties derived, no sorry, no axiomatization:
  radical_zero, radical_1, radical_prime, radical_divides, radical_pos,
  radical_le, radical_idempotent, radical_multiplicative, radical_prime_pow,
  radical_product_bound, energy_resonance_nonneg, abc_quality_nonneg,
  radical_is_square_free.
\<close>

end
