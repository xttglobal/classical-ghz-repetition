/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Entropy.FiniteEntropy

/-! Normalized positive fibres and their weighted entropy.

The chain orientation is H(X,Y)=H(Y)+H(X|Y). The conditional entropy in the
homogeneous inequality uses one joint law; null fibres carry no unit-mass law. -/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace Foundations.Entropy
open FiniteLaw
variable {α β : Type*}

/-- The normalized joint fibre, before its fixed second coordinate is removed. -/
def fibreLaw (p : FiniteLaw (α × β)) (y : β) (hy : y ∈ (snd p).support) :
    FiniteLaw (α × β) :=
  ofWeights p.support (fun z => if z.2 = y then p.mass z / (snd p).mass y else 0)
    (fun z => by split_ifs; exact div_nonneg (p.mass_nonneg z) ((snd p).mass_nonneg y); exact le_rfl)
    (by
      have hq := (snd p).mass_pos hy
      have hm := mass_map Prod.snd p y
      change (snd p).mass y = _ at hm
      have hh : (∑ z ∈ p.support, if z.2 = y then p.mass z / (snd p).mass y else 0) =
          (∑ z ∈ p.support, if z.2 = y then p.mass z else 0) / (snd p).mass y := by
        rw [sum_div]
        apply sum_congr rfl
        intro z hz
        split_ifs <;> simp
      rw [hh, ← hm, div_self hq.ne'])
    (fun z hz => by simp [(p.mass_eq_zero z).mpr hz])

@[simp] theorem mass_fibreLaw (p : FiniteLaw (α × β)) (y : β) (hy) (z : α × β) :
    (fibreLaw p y hy).mass z = if z.2 = y then p.mass z / (snd p).mass y else 0 := by
  simp [fibreLaw]

theorem support_fibreLaw_subset (p : FiniteLaw (α × β)) (y : β) (hy) :
    (fibreLaw p y hy).support ⊆ p.support := by
  intro z hz
  by_contra hp
  have hzero : (fibreLaw p y hy).mass z = 0 := by simp [(p.mass_eq_zero z).mpr hp]
  exact (mass_eq_zero _ _).mp hzero hz

theorem fibreLaw_snd (p : FiniteLaw (α × β)) (y : β) (hy) {z : α × β}
    (hz : z ∈ (fibreLaw p y hy).support) : z.2 = y := by
  by_contra h
  exact (mass_eq_zero _ _).mp (by simp [h]) hz

/-- Only a positive marginal fibre admits a normalized conditional law. -/
def conditional (p : FiniteLaw (α × β)) (y : β) (hy : y ∈ (snd p).support) :
    FiniteLaw α := map Prod.fst (fibreLaw p y hy)

theorem entropy_conditional (p : FiniteLaw (α × β)) (y : β) (hy) :
    entropy (conditional p y hy) = entropy (fibreLaw p y hy) := by
  apply entropy_map_of_injOn
  intro z hz w hw he
  exact Prod.ext he ((fibreLaw_snd p y hy hz).trans (fibreLaw_snd p y hy hw).symm)

@[simp] theorem mass_conditional (p : FiniteLaw (α × β)) (y : β) (hy) (x : α) :
    (conditional p y hy).mass x = p.mass (x,y) / (snd p).mass y := by
  rw [conditional, mass_map, sum_eq_single (x,y)]
  · simp
  · intro z hz hzx
    have hz2 := fibreLaw_snd p y hy hz
    by_cases hz1 : z.1 = x
    · exact (hzx (Prod.ext hz1 hz2)).elim
    · simp [hz1]
  · intro hz
    have hh := (mass_eq_zero (fibreLaw p y hy) (x,y)).mpr hz
    simpa only [mass_fibreLaw, ite_true] using hh

/-- Weighted average of the normalized conditional entropies. -/
def condEntropy (p : FiniteLaw (α × β)) : ℝ :=
  ∑ y ∈ (snd p).support.attach, (snd p).mass y * entropy (conditional p y y.property)

theorem condEntropy_nonneg (p : FiniteLaw (α × β)) : 0 ≤ condEntropy p :=
  sum_nonneg fun y _ => mul_nonneg (mass_nonneg _ _) (entropy_nonneg _)

private theorem weight_negMulLog_div (a b : ℝ) (hb : b ≠ 0) :
    b * Real.negMulLog (a / b) = Real.negMulLog a - (a / b) * Real.negMulLog b := by
  have h := Real.negMulLog_mul (a / b) b
  rw [div_mul_cancel₀ _ hb] at h
  linarith

theorem weighted_conditional_entropy (p : FiniteLaw (α × β)) (y : β) (hy) :
    (snd p).mass y * entropy (conditional p y hy) =
      (∑ z ∈ p.support, if z.2 = y then Real.negMulLog (p.mass z) else 0) -
      Real.negMulLog ((snd p).mass y) := by
  rw [entropy_conditional, entropy_eq_sum_of_support_subset _ p.support
    (support_fibreLaw_subset p y hy), mul_sum]
  have hs := (fibreLaw p y hy).sum_mass
  have he : ∑ z ∈ p.support, (fibreLaw p y hy).mass z = 1 := by
    rw [← hs]
    exact (sum_subset (support_fibreLaw_subset p y hy) (fun z _ hz =>
      (mass_eq_zero _ _).mpr hz)).symm
  calc
    _ = ∑ z ∈ p.support, ((if z.2 = y then Real.negMulLog (p.mass z) else 0) -
        (fibreLaw p y hy).mass z * Real.negMulLog ((snd p).mass y)) := by
      apply sum_congr rfl
      intro z hz
      rw [mass_fibreLaw]
      split_ifs
      · exact weight_negMulLog_div _ _ ((snd p).mass_pos hy).ne'
      · simp
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, he, one_mul]

theorem weighted_conditional_entropy_log (p : FiniteLaw (α × β)) (y : β) (hy) :
    (snd p).mass y * entropy (conditional p y hy) =
      ∑ z ∈ p.support, if z.2 = y then
        p.mass z * Real.log ((snd p).mass y / p.mass z) else 0 := by
  rw [entropy_conditional, entropy_eq_sum_of_support_subset _ p.support
    (support_fibreLaw_subset p y hy), mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [mass_fibreLaw]
  split_ifs
  · have hp := (p.mass_pos hz).ne'
    have hq := ((snd p).mass_pos hy).ne'
    rw [Real.negMulLog, Real.log_div hp hq, Real.log_div hq hp]
    field_simp
    <;> ring
  · simp

/-- Conditional entropy as a joint support sum; zero marginal fibres are absent. -/
theorem condEntropy_eq_sum (p : FiniteLaw (α × β)) :
    condEntropy p = ∑ z ∈ p.support,
      p.mass z * Real.log ((snd p).mass z.2 / p.mass z) := by
  simp only [condEntropy, weighted_conditional_entropy_log]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  have hy : z.2 ∈ (snd p).support := by
    simpa [snd, support_map] using mem_image_of_mem Prod.snd hz
  rw [sum_eq_single ⟨z.2, hy⟩]
  · simp
  · intro y _ he
    simp only [ite_eq_right_iff]
    intro hh
    exact (he (Subtype.ext hh.symm)).elim
  · simp

/-- Joint entropy equals second-marginal entropy plus first-given-second entropy. -/
theorem chain_rule (p : FiniteLaw (α × β)) :
    entropy p = entropy (snd p) + condEntropy p := by
  have h : condEntropy p = entropy p - entropy (snd p) := by
    simp only [condEntropy, weighted_conditional_entropy, sum_sub_distrib]
    rw [sum_comm]
    have hsum : ∀ z ∈ p.support,
        (∑ y ∈ (snd p).support.attach, if z.2 = y.val then Real.negMulLog (p.mass z) else 0) =
          Real.negMulLog (p.mass z) := by
      intro z hz
      have hy : z.2 ∈ (snd p).support := by
        simpa [snd, support_map] using mem_image_of_mem Prod.snd hz
      rw [sum_eq_single ⟨z.2, hy⟩]
      · simp
      · intro y _ he
        simp only [ite_eq_right_iff]
        intro hh
        exact (he (Subtype.ext hh.symm)).elim
      · simp
    rw [sum_congr rfl hsum]
    rw [sum_attach (snd p).support (fun y => Real.negMulLog ((snd p).mass y))]
    rfl
  linarith

/-- The swapped coordinate orientation uses the same joint law. -/
theorem chain_rule_fst (p : FiniteLaw (α × β)) :
    entropy p = entropy (fst p) + condEntropy (map Prod.swap p) := by
  have h := chain_rule (map Prod.swap p)
  rw [entropy_map_of_injective _ _ Prod.swap_injective] at h
  simpa [snd, fst, Function.comp_def] using h

end Foundations.Entropy
