/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.RandomBoxSelection
import SumDifference.BoxLifting

noncomputable section
open scoped BigOperators Classical Pointwise
namespace SumDifference.Homogenization

theorem progression_integer_box_selection (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p → 320 ≤ p →
      ∀ m : ℕ, 0 < m → m+1 < p → (1 : ℝ) < (m : ℝ)/(1280*(p : ℝ)^δ) →
      ∀ H : Finset (ZMod p × ZMod p), H.Nonempty →
      p ≤ 160*(H.image Prod.snd).card →
      (∀ y ∈ (H.image Prod.snd).erase 0,
        p ≤ (H.filter (fun z => z.2 = y)).card*m) →
      ∀ {ι : Type*} [DecidableEq ι] (R : Finset ι), R.Nonempty → ∀ a b : ι → ℤ,
      (∀ r ∈ R, (a r : ZMod p) ≠ 0) →
      (∀ r ∈ R, (|a r| + |b r|)*((m+1 : ℕ) : ℤ) < p) →
      ∃ S : Finset (ℤ × ℤ), S.Nonempty ∧
        (m : ℝ)/(1280*(p : ℝ)^δ) ≤ ((S.image Prod.snd).card : ℝ) ∧
        ∀ r ∈ R, ((S.image (fun q => a r*q.1+b r*q.2)).card : ℝ) ≤
            (2560*integerRowBudget R a b*(m : ℝ)*(p : ℝ)^(δ-1))*
              ((H.image (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card : ℝ) := by
  obtain ⟨P,hP⟩ := progression_box_selection δ hδ hδ1
  refine ⟨P,?_⟩
  intro p hp hPp hp320 m hm hmp hlarge H hH hY hmass ι hι R hR a b ha hsize
  obtain ⟨z,hout,hrows⟩ := hP p hPp hp320 m hm (by omega) H hH hY hmass R hR a b ha
  have hgt : 1 < ((rectanglePoints H (initialInterval m) (positiveInterval p m)
      z.1 z.2).image Prod.snd).card := by
    exact_mod_cast hlarge.trans_le hout
  have hd := rectangle_nonzero_dilation H (initialInterval m) (positiveInterval p m) z.1 z.2 hgt
  let S := integerRectangle H m z.1 z.2
  have hvert : (S.image Prod.snd).card =
      ((rectanglePoints H (initialInterval m) (positiveInterval p m) z.1 z.2).image Prod.snd).card :=
    integerRectangle_vertical_card H m z.1 z.2 hd hmp
  have hS : S.Nonempty := by
    have hc : 0 < (S.image Prod.snd).card := by rw [hvert]; omega
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hc
    obtain ⟨q,hq,hqy⟩ := Finset.mem_image.mp hy
    exact ⟨q,hq⟩
  refine ⟨S,hS,?_,?_⟩
  · rw [hvert]
    exact hout
  · intro r hr
    rw [show (S.image (fun q => a r*q.1+b r*q.2)).card = _ from
      integerRectangle_row_card H m z.1 z.2 hd (a r) (b r) (hsize r hr)]
    exact hrows r hr

end SumDifference.Homogenization
