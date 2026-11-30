/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

noncomputable section
open scoped BigOperators Classical
namespace SumDifference.Homogenization

/-- At least half of a finite family lies below twice a positive average
bound. This applies in particular to additive energies. -/
theorem half_below_twice_average {α : Type*} [DecidableEq α]
    (J : Finset α) (f : α → ℝ) (U : ℝ) (hU : 0 < U)
    (hf : ∀ j ∈ J, 0 ≤ f j) (hs : ∑ j ∈ J, f j ≤ (J.card : ℝ)*U) :
    J.card ≤ 2*(J.filter (fun j => f j ≤ 2*U)).card := by
  let G := J.filter (fun j => f j ≤ 2*U)
  let B := J.filter (fun j => ¬ f j ≤ 2*U)
  have hcard : G.card+B.card = J.card := Finset.card_filter_add_card_filter_not (fun j => f j ≤ 2*U)
  have hb : (B.card : ℝ)*(2*U) ≤ ∑ j ∈ B, f j := by
    calc
      _ = ∑ _ ∈ B, 2*U := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j hj => (not_le.mp (Finset.mem_filter.mp hj).2).le)
  have hbJ : ∑ j ∈ B, f j ≤ ∑ j ∈ J, f j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro j hj _
    exact hf j hj
  have hcR : (G.card : ℝ)+(B.card : ℝ) = (J.card : ℝ) := by exact_mod_cast hcard
  have hout : (J.card : ℝ) ≤ 2*(G.card : ℝ) := by nlinarith [hb.trans (hbJ.trans hs)]
  exact_mod_cast hout

end SumDifference.Homogenization
