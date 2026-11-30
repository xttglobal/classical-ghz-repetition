/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Entropy.RationalPair
import Foundations.Entropy.FiniteInequalities
import Foundations.Entropy.OrdinarySD
noncomputable section
open scoped BigOperators Classical
open Foundations.Entropy Foundations.Entropy.FiniteLaw
namespace SumDifference.Homogenization

theorem conditional_le_rational_projection (p : FiniteLaw (ℚ × ℚ)) (r : ℚ) :
    condEntropy p ≤ projEntropy p (r : Slope) := by
  let q := FiniteLaw.map (fun z : ℚ × ℚ => (z.1+r*z.2,z.2)) p
  have hinj : Function.Injective (fun z : ℚ × ℚ => (z.1+r*z.2,z.2)) := by
    intro u v he
    have hy := congrArg Prod.snd he
    have hx := congrArg Prod.fst he
    dsimp only at hx hy
    rw [hy] at hx
    exact Prod.ext (add_right_cancel hx) hy
  have he : entropy q = entropy p := entropy_map_of_injective _ p hinj
  have hY : FiniteLaw.snd q = FiniteLaw.snd p := by
    simp [q,FiniteLaw.snd,Function.comp_def]
  have hX : entropy (FiniteLaw.fst q) = projEntropy p (r : Slope) := by
    simp only [q,FiniteLaw.fst,projEntropy,FiniteLaw.map_comp]
    congr 2
  have hc := condEntropy_le q
  rw [hX] at hc
  have hq := chain_rule q
  rw [he,hY] at hq
  have hp := chain_rule p
  linarith

/-- The easy homogenization regime needs no modular construction. -/
theorem homogeneous_of_vertical_le (p : FiniteLaw (ℚ × ℚ)) (β M : ℝ)
    (hβ : 1 ≤ β) (hY : entropy (FiniteLaw.snd p) ≤ M) (hc : condEntropy p ≤ M) :
    (β-1)*entropy p+(2-β)*entropy (FiniteLaw.snd p) ≤ β*M := by
  have hj := chain_rule p
  have hmul := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hβ)
  nlinarith

theorem homogeneous_of_conditional_zero (p : FiniteLaw (ℚ × ℚ)) (β M : ℝ)
    (hc : condEntropy p = 0) (hY : entropy (FiniteLaw.snd p) ≤ β*M) :
    (β-1)*entropy p+(2-β)*entropy (FiniteLaw.snd p) ≤ β*M := by
  have hj := chain_rule p
  rw [hc] at hj
  rw [add_zero] at hj
  rw [hj]
  nlinarith

theorem conditional_le_max_finite_slopes (R : Finset Slope)
    (hR : ValidSlopeSystem R ⊤) (p : FiniteLaw (ℚ × ℚ)) :
    condEntropy p ≤ maxInputEntropy R p := by
  have hn : R.Nonempty := Finset.card_pos.mp (by have := hR.1; omega)
  obtain ⟨r,hr⟩ := hn
  have hrtop : r ≠ ⊤ := fun he => hR.2 (he ▸ hr)
  obtain ⟨q,rfl⟩ := WithTop.ne_top_iff_exists.mp hrtop
  exact (conditional_le_rational_projection p q).trans (projEntropy_le_max R p hr)

theorem homogeneous_easy_cases (R : Finset Slope) (hR : ValidSlopeSystem R ⊤)
    (β : ℝ) (hb : OrdinaryAdmissible R ⊤ β) (p : FiniteLaw (ℚ × ℚ))
    (heasy : condEntropy p = 0 ∨ entropy (FiniteLaw.snd p) ≤ maxInputEntropy R p ∨
      β ≤ 1 ∨ 2 ≤ β) :
    (β-1)*entropy p+(2-β)*entropy (FiniteLaw.snd p) ≤ β*maxInputEntropy R p := by
  have hβ := ordinaryAdmissible_ge_one R ⊤ hR.1 β hb
  have hc := conditional_le_max_finite_slopes R hR p
  have hY := hb p
  change entropy (FiniteLaw.snd p) ≤ β*maxInputEntropy R p at hY
  rcases heasy with hz | hsmall | h1 | h2
  · exact homogeneous_of_conditional_zero p β _ hz hY
  · exact homogeneous_of_vertical_le p β _ hβ hsmall hc
  · have he : β = 1 := le_antisymm h1 hβ
    rw [he] at hY ⊢
    norm_num at hY ⊢
    exact hY
  · have hj := chain_rule p
    have hm := entropy_le_two_max R hR.1 p
    have hmul := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h2)
    nlinarith

end SumDifference.Homogenization
