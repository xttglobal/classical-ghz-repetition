/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
noncomputable section
open scoped BigOperators Classical Topology
open Filter
namespace SumDifference.Homogenization

theorem linear_le_constant_pow (q : ℝ) (hq : 1 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ e : ℕ, (e : ℝ)+1 ≤ C*q^e := by
  let f : ℕ → ℝ := fun e => ((e : ℝ)+1)/q^e
  have ht : Tendsto f atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hq
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hq
    simpa only [pow_one,pow_zero,← add_div,zero_add] using h1.add h0
  obtain ⟨E,hE⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let C : ℝ := 1+∑ e ∈ Finset.range E, f e
  have hf (e : ℕ) : 0 ≤ f e := by dsimp only [f]; positivity
  have hC : 1 ≤ C := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun e _ => hf e))
  refine ⟨C,hC,?_⟩
  intro e
  have he : f e ≤ C := by
    by_cases heE : E ≤ e
    · exact (hE e heE).le.trans hC
    · have hm : e ∈ Finset.range E := Finset.mem_range.mpr (by omega)
      exact (Finset.single_le_sum (fun t _ => hf t) hm).trans
        (by dsimp only [C]; linarith)
  have hp : 0 < q^e := pow_pos (lt_trans zero_lt_one hq) e
  exact (div_le_iff₀ hp).mp he


/-- The elementary subpolynomial divisor bound, useful for replacing the
prime-number-theorem step in the progression-expansion proof. -/
theorem card_divisors_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C*(n : ℝ)^ε := by
  obtain ⟨C₀,hC₀,hbound⟩ := linear_le_constant_pow ((2 : ℝ)^ε)
    (Real.one_lt_rpow (by norm_num) hε)
  have hlarge : ∀ᶠ p : ℕ in atTop, (2 : ℝ) ≤ (p : ℝ)^ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)
  obtain ⟨P,hP⟩ := eventually_atTop.mp hlarge
  refine ⟨C₀^P,pow_pos (lt_of_lt_of_le zero_lt_one hC₀) P,?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn,hε.ne']
  have hp (p : ℕ) (hpn : p ∈ n.primeFactors) :
      ((n.factorization p : ℕ) : ℝ)+1 ≤
        (if p < P then C₀ else 1)*((p : ℝ)^ε)^(n.factorization p) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpn).two_le
    by_cases hsmall : p < P
    · rw [if_pos hsmall]
      apply (hbound (n.factorization p)).trans
      apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one hC₀)
      exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) (Real.rpow_le_rpow
        (by norm_num) hp2 hε.le) _
    · rw [if_neg hsmall,one_mul]
      have he : ((n.factorization p : ℕ) : ℝ)+1 ≤ (2 : ℝ)^(n.factorization p) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))
      exact he.trans (pow_le_pow_left₀ (by norm_num) (hP p (by omega)) _)
  have hfactor : ∏ p ∈ n.primeFactors, ((p : ℝ)^ε)^(n.factorization p) = (n : ℝ)^ε := by
    have hpow (p : ℕ) : ((p : ℝ)^ε)^(n.factorization p) =
        ((p : ℝ)^(n.factorization p))^ε := by
      calc
        _ = (p : ℝ)^(ε*(n.factorization p : ℝ)) := by
          rw [Real.rpow_mul (Nat.cast_nonneg _)]; simp only [Real.rpow_natCast]
        _ = (p : ℝ)^((n.factorization p : ℝ)*ε) := by rw [mul_comm ε]
        _ = _ := Real.rpow_natCast_mul (Nat.cast_nonneg _) _ _
    simp_rw [hpow]
    rw [Real.finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg _) _)]
    congr 1
    have hh := Nat.prod_factorization_pow_eq_self hn
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hh
    exact_mod_cast hh
  have hconstant : (∏ p ∈ n.primeFactors, if p < P then C₀ else 1) ≤ C₀^P := by
    have he : (∏ p ∈ n.primeFactors, if p < P then C₀ else 1) =
        C₀^((n.primeFactors.filter (fun p => p < P)).card) := by
      rw [Finset.prod_ite]
      simp
    rw [he]
    apply pow_le_pow_right₀ hC₀
    apply (Finset.card_le_card (show n.primeFactors.filter (fun p => p < P) ⊆ Finset.range P from
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans
    exact (Finset.card_range P).le
  rw [Nat.card_divisors hn,Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < P then C₀ else 1)*((p : ℝ)^ε)^(n.factorization p) :=
      Finset.prod_le_prod (fun p _ => by positivity) (fun p hpn => by
        simpa only [Nat.cast_add,Nat.cast_one] using hp p hpn)
    _ = (∏ p ∈ n.primeFactors, if p < P then C₀ else 1)*(n : ℝ)^ε := by
      rw [Finset.prod_mul_distrib,hfactor]
    _ ≤ _ := mul_le_mul_of_nonneg_right hconstant (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end SumDifference.Homogenization
