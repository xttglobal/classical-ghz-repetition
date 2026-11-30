/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.TypeClassCounts

/-! Exact multinomial entropy formulas and their full entropy rate from
a uniform logarithmic factorial remainder bound, including zero counts. -/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace SumDifference.Homogenization

def factorialEntropyError (n : ℕ) : ℝ :=
  Real.log (Nat.factorial n : ℝ)-((n : ℝ)*Real.log (n : ℝ)-(n : ℝ))

/-- A uniform logarithmic bound for the factorial entropy remainder, including zero. -/
theorem factorialEntropyError_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |factorialEntropyError n| ≤ C+Real.log ((n : ℝ)+1) := by
  let L : ℝ := 1-(12 : ℝ)⁻¹-Real.log 2/2
  let U : ℝ := Real.log (Stirling.stirlingSeq 1)
  let C : ℝ := |L|+|U|+|Real.log 2|
  have hC : 0 ≤ C := by positivity
  refine ⟨C,hC,?_⟩
  intro n
  cases n with
  | zero => simpa [factorialEntropyError] using hC
  | succ k =>
    have hn : 0 < ((k+1 : ℕ) : ℝ) := by positivity
    have hNlog : 0 ≤ Real.log (((k+1 : ℕ) : ℝ)+1) := Real.log_nonneg (by push_cast; have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
    have h2log : 0 ≤ Real.log (2*((k+1 : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
    have hlo : L ≤ Real.log (Stirling.stirlingSeq (k+1)) := Stirling.log_stirlingSeq_bounded_by_constant k
    have hhi : Real.log (Stirling.stirlingSeq (k+1)) ≤ U :=
      Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
    have hf := Stirling.log_stirlingSeq_formula (k+1)
    rw [Real.log_div hn.ne' (Real.exp_ne_zero 1),Real.log_exp] at hf
    have he : factorialEntropyError (k+1) =
        Real.log (Stirling.stirlingSeq (k+1))+1/2*Real.log (2*((k+1 : ℕ) : ℝ)) := by
      unfold factorialEntropyError
      nlinarith [hf]
    have hlog : Real.log (2*((k+1 : ℕ) : ℝ)) ≤ Real.log 2+Real.log (((k+1 : ℕ) : ℝ)+1) := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn.ne']
      exact add_le_add (le_refl (Real.log 2)) (Real.log_le_log hn (by linarith))
    rw [he]
    apply abs_le.mpr
    constructor
    · have hL := neg_abs_le L
      dsimp [C]
      nlinarith [abs_nonneg U,abs_nonneg (Real.log 2)]
    · have hU := le_abs_self U
      have h2 := le_abs_self (Real.log 2)
      dsimp [C]
      nlinarith [abs_nonneg L,abs_nonneg U,abs_nonneg (Real.log 2)]

/-- The factorial remainder divided by the ambient word length tends to zero,
uniformly for every count bounded by that length. -/
theorem factorialEntropyError_normalized_tendsto (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n+1) :
    Tendsto (fun n => factorialEntropyError (k n)/((n : ℝ)+1)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := factorialEntropyError_bound
  have hN : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
        (tendsto_add_atTop_nat 1)
  have hinv := tendsto_inv_atTop_zero.comp hN
  have hlog := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hN
  simp only [Function.comp_def,pow_one,one_mul,add_zero] at hlog
  have hboundlim : Tendsto (fun n : ℕ => (C+Real.log 2+Real.log ((n : ℝ)+1))/((n : ℝ)+1))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul,mul_zero,zero_add,div_eq_mul_inv,add_mul] using
      (hinv.const_mul (C+Real.log 2)).add hlog
  apply squeeze_zero_norm _ hboundlim
  intro n
  rw [norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hn : 0 < (n : ℝ)+1 := by positivity
  have hkn : (k n : ℝ)+1 ≤ 2*((n : ℝ)+1) := by
    have hh : (k n : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hk n
    have h0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hh := Real.log_le_log (by positivity : 0 < (k n : ℝ)+1) hkn
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn.ne'] at hh
  simpa only [Real.norm_eq_abs] using (hb (k n)).trans (by linarith)

/-- Exact factorial identity for the logarithm of a multinomial count. -/
theorem log_multinomial {α : Type*} [Fintype α] (k : α → ℕ) :
    Real.log (Nat.multinomial Finset.univ k : ℝ) =
      Real.log (Nat.factorial (∑ a, k a) : ℝ)-∑ a, Real.log (Nat.factorial (k a) : ℝ) := by
  have hm := Nat.multinomial_spec Finset.univ k
  have hx : (∏ a, (Nat.factorial (k a) : ℝ))*(Nat.multinomial Finset.univ k : ℝ) =
      (Nat.factorial (∑ a, k a) : ℝ) := by exact_mod_cast hm
  have hp : (∏ a, (Nat.factorial (k a) : ℝ)) ≠ 0 := by positivity
  have hM : (Nat.multinomial Finset.univ k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
  have hl := congrArg Real.log hx
  rw [Real.log_mul hp hM,Real.log_prod (fun a _ => by positivity)] at hl
  linarith

/-- One cell of a finite type class, with zero counts allowed. -/
theorem count_entropy_identity (N k : ℕ) (hN : N ≠ 0) :
    (N : ℝ)*Real.negMulLog ((k : ℝ)/(N : ℝ)) =
      -(k : ℝ)*Real.log (k : ℝ)+(k : ℝ)*Real.log (N : ℝ) := by
  by_cases hk : k = 0
  · simp [hk]
  · unfold Real.negMulLog
    rw [Real.log_div (Nat.cast_ne_zero.mpr hk) (Nat.cast_ne_zero.mpr hN)]
    field_simp
    ring

/-- The exact normalized multinomial entropy formula, including every zero atom. -/
theorem multinomial_entropy_identity {α : Type*} [Fintype α] (N : ℕ) (hN : N ≠ 0)
    (k : α → ℕ) (hsum : ∑ a, k a = N) :
    Real.log (Nat.multinomial Finset.univ k : ℝ)/(N : ℝ) =
      (∑ a, Real.negMulLog ((k a : ℝ)/(N : ℝ)))+
        (factorialEntropyError N-∑ a, factorialEntropyError (k a))/(N : ℝ) := by
  have hcast : ∑ a, (k a : ℝ) = (N : ℝ) := by exact_mod_cast hsum
  have he : (N : ℝ)*(∑ a, Real.negMulLog ((k a : ℝ)/(N : ℝ))) =
      -(∑ a, (k a : ℝ)*Real.log (k a : ℝ))+(N : ℝ)*Real.log (N : ℝ) := by
    rw [Finset.mul_sum]
    simp_rw [count_entropy_identity N _ hN]
    simp only [Finset.sum_add_distrib,neg_mul,Finset.sum_neg_distrib,← Finset.sum_mul,hcast]
  have herr : ∑ a, factorialEntropyError (k a) =
      (∑ a, Real.log (Nat.factorial (k a) : ℝ))-
        (∑ a, (k a : ℝ)*Real.log (k a : ℝ))+(N : ℝ) := by
    simp only [factorialEntropyError,Finset.sum_sub_distrib,hcast]
    ring
  have hl := log_multinomial k
  rw [hsum] at hl
  have hraw : Real.log (Nat.multinomial Finset.univ k : ℝ) =
      (N : ℝ)*(∑ a, Real.negMulLog ((k a : ℝ)/(N : ℝ)))+
        factorialEntropyError N-∑ a, factorialEntropyError (k a) := by
    rw [he,herr,factorialEntropyError]
    linarith
  rw [hraw]
  field_simp
  ring

/-- Multinomial cardinality has the full entropy rate whenever the count
fractions converge. -/
theorem multinomial_entropy_tendsto {α : Type*} [Fintype α]
    (k : ℕ → α → ℕ) (p : α → ℝ) (hsum : ∀ n, ∑ a, k n a = n+1)
    (hcounts : ∀ a, Tendsto (fun n => (k n a : ℝ)/((n : ℝ)+1)) atTop (𝓝 (p a))) :
    Tendsto (fun n => Real.log (Nat.multinomial Finset.univ (k n) : ℝ)/((n : ℝ)+1))
      atTop (𝓝 (∑ a, Real.negMulLog (p a))) := by
  have hka (a : α) (n : ℕ) : k n a ≤ n+1 := by
    rw [← hsum n]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have he := factorialEntropyError_normalized_tendsto (fun n => n+1) (fun _ => le_rfl)
  have hsumE := tendsto_finsetSum Finset.univ (fun a _ =>
    factorialEntropyError_normalized_tendsto (fun n => k n a) (hka a))
  have hsumH := tendsto_finsetSum Finset.univ (fun a _ =>
    Real.continuous_negMulLog.continuousAt.tendsto.comp (hcounts a))
  have ht := hsumH.add (he.sub hsumE)
  simp only [Finset.sum_const_zero,sub_zero,add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun n => by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,Finset.sum_div,sub_div] using
      (multinomial_entropy_identity (n+1) (by omega) (k n) (hsum n)).symm)

end SumDifference.Homogenization
