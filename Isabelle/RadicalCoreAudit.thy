theory RadicalCoreAudit
  imports RadicalCore
begin
ML \<open>
  val allowed = ["prime_divisors_def_raw", "radical_def_raw", "energy_resonance_def_raw",
    "abc_quality_def_raw", "square_free_def_raw"];
  val unexpected = Theory.all_axioms_of @{theory}
    |> map #1
    |> filter (fn name => Long_Name.qualifier name = "RadicalCore"
      andalso not (member (op =) allowed (Long_Name.base_name name)));
  val _ = if null unexpected then () else error ("Unproved core axioms: " ^ commas unexpected);
  val checked = @{thms prime_divisors_finite prime_divisors_subset_divisors prime_divisors_bounded prime_divisors_1 prime_in_divisors radical_zero radical_1 radical_prime prod_primes_dvd radical_divides radical_pos radical_le radical_idempotent radical_multiplicative radical_prime_pow radical_product_bound energy_resonance_nonneg abc_quality_nonneg radical_is_square_free};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Core proof depends on an oracle (including sorry)";
  val _ = writeln "PASS: all 19 RadicalCore results have no oracle dependencies";
\<close>
end
