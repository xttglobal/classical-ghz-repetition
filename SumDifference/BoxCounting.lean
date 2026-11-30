/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

noncomputable section
open scoped BigOperators Classical Pointwise
namespace SumDifference.Homogenization

theorem sum_filter_card_switch {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Ω : Finset α) (Y : Finset β) (P : α → β → Prop) :
    ∑ ω ∈ Ω, (Y.filter (P ω)).card = ∑ y ∈ Y, (Ω.filter (fun ω => P ω y)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

theorem anchored_pair_injective {K : Type*} [Field K] (y : K) (hy : y ≠ 0) :
    Function.Injective (fun z : K × K => (y/z.1,(-y)*z.2)) := by
  intro u v he
  apply Prod.ext
  · have hx := congrArg Prod.fst he
    dsimp only at hx
    apply inv_injective
    exact mul_left_cancel₀ hy (by simpa only [div_eq_mul_inv] using hx)
  · have ht := congrArg Prod.snd he
    dsimp only at ht
    exact mul_left_cancel₀ (neg_ne_zero.mpr hy) ht

theorem anchored_pair_image_card {K : Type*} [Field K] [DecidableEq K]
    (y : K) (hy : y ≠ 0) (S : Finset (K × K)) :
    (S.image (fun z => (y/z.1,(-y)*z.2))).card = S.card :=
  Finset.card_image_of_injective S (anchored_pair_injective y hy)

theorem sum_card_translate_hits {α : Type*} [Fintype α] [DecidableEq α]
    [AddGroup α] (A T : Finset α) :
    ∑ t : α, (A.filter (fun a => a-t ∈ T)).card = A.card*T.card := by
  have hinner (a : α) : ∑ t : α, (if a-t ∈ T then (1 : ℕ) else 0) = T.card := by
    calc
      _ = ∑ u : α, if u ∈ T then (1 : ℕ) else 0 :=
        Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun t => rfl)
      _ = _ := by simp
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp [hinner]

/-- Multiplication by a unit transports the uniform translation
average exactly. -/

theorem sum_card_unit_translate_hits {K : Type*} [Fintype K] [DecidableEq K]
    [Ring K] (u : Kˣ) (A T : Finset K) :
    ∑ t : K, (A.filter (fun a => a-u.val*t ∈ T)).card = A.card*T.card := by
  calc
    _ = ∑ s : K, (A.filter (fun a => a-s ∈ T)).card :=
      Fintype.sum_equiv u.mulLeft _ _ (fun t => rfl)
    _ = _ := sum_card_translate_hits A T

end SumDifference.Homogenization
