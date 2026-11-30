/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.BoxExpansion

noncomputable section
open scoped BigOperators Classical Pointwise
namespace SumDifference.Homogenization

theorem rectangle_row_translation_sum {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (H : Finset (K × K)) (I J : Finset K) (u : Kˣ) (b d : K) :
    ∑ t : K, ((rectanglePoints H I J d t).image (fun z => u.val*z.1+b*z.2)).card ≤
      (H.image (fun z => u.val*z.1+b*z.2)).card*
        (rectangleRowWindow I J u.val b d).card := by
  calc
    _ ≤ ∑ t : K, ((H.image (fun z => u.val*z.1+b*z.2)).filter
          (fun q => q-u.val*t ∈ rectangleRowWindow I J u.val b d)).card :=
      Finset.sum_le_sum (fun t _ => rectangle_row_card H I J u.val b d t)
    _ = _ := sum_card_unit_translate_hits u _ _

theorem rectangle_integer_row_window_card {p : ℕ} [Fact p.Prime]
    (m : ℕ) (hm : 0 < m) (a b : ℤ) (d : ZMod p) :
    (rectangleRowWindow (initialInterval m) (positiveInterval p m)
      (a : ZMod p) (b : ZMod p) d).card ≤
      (2*(a.natAbs+b.natAbs)+1)*m := by
  have hs : rectangleRowWindow (initialInterval m) (positiveInterval p m)
      (a : ZMod p) (b : ZMod p) d ⊆
      ((integerBox m).image (fun z => ((a*z.1+b*z.2 : ℤ) : ZMod p))).image
        (fun q => d*q) := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hzI,hzJ⟩ := Finset.mem_product.mp hz
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp hzI
    obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hzJ
    have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg _
    have him : (i : ℤ) < m := by exact_mod_cast Finset.mem_range.mp hi
    have hj1 : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hjm : (j : ℤ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    apply Finset.mem_image.mpr
    refine ⟨((a*(i : ℤ)+b*(j : ℤ) : ℤ) : ZMod p),?_,?_⟩
    · exact Finset.mem_image.mpr ⟨((i : ℤ),(j : ℤ)),
        Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hi0,him⟩,
          Finset.mem_Icc.mpr ⟨hj1,hjm⟩⟩,rfl⟩
    · rw [← hei,← hej]
      simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
  exact (Finset.card_le_card hs).trans
    (Finset.card_image_le.trans (integerBox_modular_row_card p m hm a b))

theorem rectangle_integer_row_translation_sum {p : ℕ} [Fact p.Prime]
    (H : Finset (ZMod p × ZMod p)) (m : ℕ) (hm : 0 < m)
    (a b : ℤ) (ha : (a : ZMod p) ≠ 0) (d : ZMod p) :
    ∑ t : ZMod p, ((rectanglePoints H (initialInterval m) (positiveInterval p m) d t).image
      (fun z => (a : ZMod p)*z.1+(b : ZMod p)*z.2)).card ≤
      (H.image (fun z => (a : ZMod p)*z.1+(b : ZMod p)*z.2)).card*
        ((2*(a.natAbs+b.natAbs)+1)*m) := by
  exact (rectangle_row_translation_sum H (initialInterval m) (positiveInterval p m)
    (Units.mk0 (a : ZMod p) ha) (b : ZMod p) d).trans
      (Nat.mul_le_mul_left _ (rectangle_integer_row_window_card m hm a b d))

theorem rectangle_integer_row_total {p : ℕ} [Fact p.Prime]
    (H : Finset (ZMod p × ZMod p)) (m : ℕ) (hm : 0 < m)
    (a b : ℤ) (ha : (a : ZMod p) ≠ 0) :
    ∑ z : ZMod p × ZMod p,
      ((rectanglePoints H (initialInterval m) (positiveInterval p m) z.1 z.2).image
        (fun q => (a : ZMod p)*q.1+(b : ZMod p)*q.2)).card ≤
      p*(H.image (fun q => (a : ZMod p)*q.1+(b : ZMod p)*q.2)).card*
        ((2*(a.natAbs+b.natAbs)+1)*m) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ d : ZMod p, (H.image (fun q => (a : ZMod p)*q.1+(b : ZMod p)*q.2)).card*
        ((2*(a.natAbs+b.natAbs)+1)*m) :=
      Finset.sum_le_sum (fun d _ => rectangle_integer_row_translation_sum H m hm a b ha d)
    _ = _ := by simp [ZMod.card]; ring

def rectangleRowCost {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (H : Finset (ZMod p × ZMod p)) (m : ℕ) (R : Finset ι) (a b : ι → ℤ)
    (z : ZMod p × ZMod p) : ℝ :=
  ∑ r ∈ R,
    (((rectanglePoints H (initialInterval m) (positiveInterval p m) z.1 z.2).image
      (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card : ℝ)/
    ((H.image (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card : ℝ)

def integerRowBudget {ι : Type*} [DecidableEq ι]
    (R : Finset ι) (a b : ι → ℤ) : ℝ :=
  ∑ r ∈ R, ((2*((a r).natAbs+(b r).natAbs)+1 : ℕ) : ℝ)

theorem rectangleRowCost_nonneg {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (H : Finset (ZMod p × ZMod p)) (m : ℕ) (R : Finset ι) (a b : ι → ℤ)
    (z : ZMod p × ZMod p) : 0 ≤ rectangleRowCost H m R a b z := by
  exact Finset.sum_nonneg (fun r _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem rectangleRowCost_total {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (H : Finset (ZMod p × ZMod p)) (hH : H.Nonempty)
    (m : ℕ) (hm : 0 < m) (R : Finset ι) (a b : ι → ℤ)
    (ha : ∀ r ∈ R, (a r : ZMod p) ≠ 0) :
    ∑ z : ZMod p × ZMod p, rectangleRowCost H m R a b z ≤
      (p : ℝ)*(m : ℝ)*integerRowBudget R a b := by
  unfold rectangleRowCost
  rw [Finset.sum_comm]
  have hterm (r : ι) (hr : r ∈ R) :
      (∑ z : ZMod p × ZMod p,
        (((rectanglePoints H (initialInterval m) (positiveInterval p m) z.1 z.2).image
          (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card : ℝ)/
        ((H.image (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card : ℝ)) ≤
      (p : ℝ)*(m : ℝ)*((2*((a r).natAbs+(b r).natAbs)+1 : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) <
        (H.image (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card := by
      exact_mod_cast Finset.card_pos.mpr (hH.image _)
    rw [← Finset.sum_div]
    apply (div_le_iff₀ hpos).mpr
    have h := rectangle_integer_row_total H m hm (a r) (b r) (ha r hr)
    have hR : (∑ z : ZMod p × ZMod p,
        (((rectanglePoints H (initialInterval m) (positiveInterval p m) z.1 z.2).image
          (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card : ℝ)) ≤
        (p : ℝ)*
          ((H.image (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card : ℝ)*
          (((2*((a r).natAbs+(b r).natAbs)+1 : ℕ) : ℝ)*(m : ℝ)) := by exact_mod_cast h
    apply hR.trans_eq
    ring
  calc
    _ ≤ ∑ r ∈ R, (p : ℝ)*(m : ℝ)*((2*((a r).natAbs+(b r).natAbs)+1 : ℕ) : ℝ) :=
      Finset.sum_le_sum hterm
    _ = _ := by rw [← Finset.mul_sum]; rfl

theorem integerRowBudget_pos {ι : Type*} [DecidableEq ι]
    (R : Finset ι) (hR : R.Nonempty) (a b : ι → ℤ) : 0 < integerRowBudget R a b := by
  apply Finset.sum_pos
  · intro r hr
    positivity
  · exact hR

theorem rectangle_row_le_cost {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (H : Finset (ZMod p × ZMod p)) (hH : H.Nonempty)
    (m : ℕ) (R : Finset ι) (a b : ι → ℤ) (z : ZMod p × ZMod p)
    (r : ι) (hr : r ∈ R) :
    (((rectanglePoints H (initialInterval m) (positiveInterval p m) z.1 z.2).image
      (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card : ℝ) ≤
      rectangleRowCost H m R a b z*
        ((H.image (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card : ℝ) := by
  have hpos : (0 : ℝ) <
      (H.image (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card := by
    exact_mod_cast Finset.card_pos.mpr (hH.image _)
  apply (div_le_iff₀ hpos).mp
  let f : ι → ℝ := fun s =>
    (((rectanglePoints H (initialInterval m) (positiveInterval p m) z.1 z.2).image
      (fun q => (a s : ZMod p)*q.1+(b s : ZMod p)*q.2)).card : ℝ)/
      ((H.image (fun q => (a s : ZMod p)*q.1+(b s : ZMod p)*q.2)).card : ℝ)
  have hsingle : f r ≤ ∑ s ∈ R, f s := Finset.single_le_sum
    (fun s hs => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hr
  have hsum : (∑ s ∈ R, f s) = rectangleRowCost H m R a b z := by
    unfold rectangleRowCost
    apply Finset.sum_congr rfl
    intro s hs
    dsimp only [f]
  exact hsingle.trans_eq hsum

end SumDifference.Homogenization
