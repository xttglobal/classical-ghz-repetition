/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.BoxRowAverages
import SumDifference.BoxSelection

noncomputable section
open scoped BigOperators Classical Pointwise
namespace SumDifference.Homogenization

theorem progression_box_selection (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p → 320 ≤ p →
      ∀ m : ℕ, 0 < m → m < p → ∀ H : Finset (ZMod p × ZMod p), H.Nonempty →
      p ≤ 160*(H.image Prod.snd).card →
      (∀ y ∈ (H.image Prod.snd).erase 0,
        p ≤ (H.filter (fun z => z.2 = y)).card*m) →
      ∀ {ι : Type*} [DecidableEq ι] (R : Finset ι), R.Nonempty → ∀ a b : ι → ℤ,
      (∀ r ∈ R, (a r : ZMod p) ≠ 0) →
      ∃ z : ZMod p × ZMod p,
        (m : ℝ)/(1280*(p : ℝ)^δ) ≤
          (((rectanglePoints H (initialInterval m) (positiveInterval p m)
            z.1 z.2).image Prod.snd).card : ℝ) ∧
        ∀ r ∈ R,
          (((rectanglePoints H (initialInterval m) (positiveInterval p m) z.1 z.2).image
            (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card : ℝ) ≤
            (2560*integerRowBudget R a b*(m : ℝ)*(p : ℝ)^(δ-1))*
              ((H.image (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card : ℝ) := by
  obtain ⟨P,hP⟩ := progression_box_output_mean δ hδ hδ1
  refine ⟨P,?_⟩
  intro p hp hPp hp320 m hm hmp H hH hY hmass ι hι R hR a b ha
  let Ω : Finset (ZMod p × ZMod p) := Finset.univ
  let B : ZMod p × ZMod p → ℝ := fun z =>
    ((rectanglePoints H (initialInterval m) (positiveInterval p m) z.1 z.2).image Prod.snd).card
  let C := rectangleRowCost H m R a b
  let b0 : ℝ := (m : ℝ)/(640*(p : ℝ)^δ)
  let U : ℝ := integerRowBudget R a b*(m : ℝ)/(p : ℝ)
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbudget := integerRowBudget_pos R hR a b
  have hb0 : 0 < b0 := by dsimp only [b0]; positivity
  have hU : 0 < U := by dsimp only [U]; positivity
  have hB : ∀ z ∈ Ω, B z ≤ (m : ℝ) := by
    intro z hz
    have hc := rectangle_vertical_card H (initialInterval m) (positiveInterval p m) z.1 z.2
    have hJ : (positiveInterval p m).card ≤ m := by
      apply Finset.card_image_le.trans
      rw [Nat.card_Icc]
      omega
    dsimp only [B]
    exact_mod_cast hc.trans hJ
  have hBsum : (Ω.card : ℝ)*b0 ≤ ∑ z ∈ Ω, B z :=
    hP p hPp hp320 m hm hmp H hY hmass
  have hCsum : ∑ z ∈ Ω, C z ≤ (Ω.card : ℝ)*U := by
    apply (rectangleRowCost_total H hH m hm R a b ha).trans_eq
    dsimp only [Ω,U]
    simp only [Finset.card_univ,Fintype.card_prod,ZMod.card,Nat.cast_mul]
    field_simp
    <;> ring
  obtain ⟨z,hz,hout,hcost⟩ := finite_select_output_cost Ω Finset.univ_nonempty
    B C b0 (m : ℝ) U hb0 hU hB (fun z _ => rectangleRowCost_nonneg H m R a b z)
      hBsum hCsum
  have hbhalf : b0/2 = (m : ℝ)/(1280*(p : ℝ)^δ) := by dsimp only [b0]; ring
  have hcostid : 4*(m : ℝ)*U/b0 =
      2560*integerRowBudget R a b*(m : ℝ)*(p : ℝ)^(δ-1) := by
    dsimp only [U,b0]
    rw [Real.rpow_sub hpR,Real.rpow_one]
    field_simp
    <;> ring
  refine ⟨z,?_,?_⟩
  · rw [← hbhalf]
    exact hout
  · intro r hr
    apply (rectangle_row_le_cost H hH m R a b z r hr).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact hcost.trans_eq hcostid

end SumDifference.Homogenization
