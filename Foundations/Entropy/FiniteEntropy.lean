/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Entropy.FiniteLaw

/-! Natural-log entropy on finite support, without a finite ambient alphabet. -/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace Foundations.Entropy
open FiniteLaw
variable {α β : Type*}

def entropy (p : FiniteLaw α) : ℝ := ∑ a ∈ p.support, Real.negMulLog (p.mass a)

theorem entropy_eq_sum_of_support_subset (p : FiniteLaw α) (A : Finset α)
    (hA : p.support ⊆ A) : entropy p = ∑ a ∈ A, Real.negMulLog (p.mass a) := by
  apply sum_subset hA
  intro a ha hp
  simp [(p.mass_eq_zero a).mpr hp]

theorem entropy_nonneg (p : FiniteLaw α) : 0 ≤ entropy p :=
  sum_nonneg fun a _ => Real.negMulLog_nonneg (p.mass_nonneg a) (p.mass_le_one a)

@[simp] theorem entropy_dirac (a : α) : entropy (dirac a) = 0 := by simp [entropy]

theorem entropy_map_of_injOn (f : α → β) (p : FiniteLaw α)
    (hf : Set.InjOn f (p.support : Set α)) : entropy (map f p) = entropy p := by
  rw [entropy, support_map, sum_image]
  · apply sum_congr rfl
    intro a ha
    rw [mass_map_of_injOn f p hf ha]
  · exact hf

theorem entropy_map_of_injective (f : α → β) (p : FiniteLaw α)
    (hf : Function.Injective f) : entropy (map f p) = entropy p :=
  entropy_map_of_injOn f p hf.injOn

@[simp] theorem entropy_map_const (p : FiniteLaw α) (b : β) :
    entropy (map (fun _ => b) p) = 0 := by simp

@[simp] theorem entropy_uniform (A : Finset α) (hA : A.Nonempty) :
    entropy (uniform A hA) = Real.log (A.card : ℝ) := by
  have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  simp only [entropy, support_uniform, mass_uniform]
  calc
    _ = ∑ _a ∈ A, Real.negMulLog ((A.card : ℝ)⁻¹) := by
      apply sum_congr rfl
      intro a ha
      rw [if_pos ha]
    _ = _ := by simp [Real.negMulLog, Real.log_inv, hc]

@[simp] theorem entropy_prod (p : FiniteLaw α) (q : FiniteLaw β) :
    entropy (prod p q) = entropy p + entropy q := by
  simp only [entropy, support_prod, sum_product, mass_prod, Real.negMulLog_mul,
    sum_add_distrib, ← mul_sum, ← sum_mul, sum_mass, one_mul, mul_one]

end Foundations.Entropy
