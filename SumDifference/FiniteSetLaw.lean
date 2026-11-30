/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Entropy.OrdinarySD
noncomputable section
open scoped BigOperators Classical
open Foundations.Entropy Foundations.Entropy.FiniteLaw
namespace SumDifference.Homogenization

theorem exists_uniform_vertical_law (G : Finset (ℚ × ℚ)) (hG : G.Nonempty) :
    ∃ p : FiniteLaw (ℚ × ℚ), p.support ⊆ G ∧
      FiniteLaw.snd p = uniform (G.image Prod.snd) (hG.image Prod.snd) := by
  let sx : ℚ → ℚ := fun y => if h : ∃ x : ℚ, (x,y) ∈ G then Classical.choose h else 0
  have hs (y : ℚ) (hy : y ∈ G.image Prod.snd) : (sx y,y) ∈ G := by
    obtain ⟨z,hz,hzy⟩ := Finset.mem_image.mp hy
    have hex : ∃ x : ℚ, (x,y) ∈ G := ⟨z.1,by rw [← hzy]; simpa using hz⟩
    simpa only [sx,dif_pos hex] using Classical.choose_spec hex
  let p := FiniteLaw.map (fun y => (sx y,y)) (uniform (G.image Prod.snd) (hG.image Prod.snd))
  refine ⟨p,?_,?_⟩
  · intro z hz
    simp only [p,support_map,support_uniform,Finset.mem_image] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact hs y (Finset.mem_image.mpr hy)
  · simp only [p,FiniteLaw.snd,FiniteLaw.map_comp]
    exact FiniteLaw.map_id _

/-- One selected law has the exact vertical entropy and simultaneous
support-cardinality bounds for every symbol projection. -/
theorem exists_vertical_entropy_witness (G : Finset (ℚ × ℚ)) (hG : G.Nonempty) :
    ∃ p : FiniteLaw (ℚ × ℚ), p.support ⊆ G ∧
      entropy (FiniteLaw.snd p) = Real.log ((G.image Prod.snd).card : ℝ) ∧
      ∀ (α : Type*) (f : ℚ × ℚ → α),
        entropy (FiniteLaw.map f p) ≤ Real.log ((G.image f).card : ℝ) := by
  obtain ⟨p,hpG,hpY⟩ := exists_uniform_vertical_law G hG
  refine ⟨p,hpG,?_,?_⟩
  · rw [hpY,entropy_uniform]
  · intro α f
    apply entropy_le_log_card
    intro a ha
    simp only [support_map,Finset.mem_image] at ha
    obtain ⟨z,hz,rfl⟩ := ha
    exact Finset.mem_image.mpr ⟨z,hpG hz,rfl⟩
/-- Ordinary admissibility applies to finite sets after selecting one
point per vertical fiber. The original fibers need not have equal sizes. -/
theorem ordinary_finite_set_bound (R : Finset Slope) (hR : ValidSlopeSystem R ⊤)
    (β : ℝ) (hb : OrdinaryAdmissible R ⊤ β) (G : Finset (ℚ × ℚ))
    (hG : G.Nonempty) (M : ℝ)
    (hinputs : ∀ r ∈ R, Real.log ((G.image (projection r)).card : ℝ) ≤ M) :
    Real.log ((G.image Prod.snd).card : ℝ) ≤ β*M := by
  obtain ⟨p,hpG,hpY,hpInputs⟩ := exists_vertical_entropy_witness G hG
  have hinput (r : Slope) (hr : r ∈ R) : projEntropy p r ≤ M := by
    have h := hpInputs ℚ (projection r)
    have hi : @Finset.image (ℚ × ℚ) ℚ (fun a b => Classical.propDecidable (a = b))
        (projection r) G = G.image (projection r) := by
      ext x
      simp only [Finset.mem_image]
    rw [hi] at h
    exact h.trans (hinputs r hr)
  have hm : maxInputEntropy R p ≤ M := maxInputEntropy_le R p
    (Finset.card_pos.mp (by have := hR.1; omega)) M hinput
  have hβ : 0 ≤ β := le_trans (by norm_num) (ordinaryAdmissible_ge_one R ⊤ hR.1 β hb)
  have ho := hb p
  change entropy (FiniteLaw.snd p) ≤ β*maxInputEntropy R p at ho
  rw [hpY] at ho
  exact ho.trans (mul_le_mul_of_nonneg_left hm hβ)
end SumDifference.Homogenization

namespace SumDifference.Homogenization

def rationalizeIntegerSet (S : Finset (ℤ × ℤ)) : Finset (ℚ × ℚ) :=
  S.image (fun z => ((z.1 : ℚ),(z.2 : ℚ)))

theorem rationalizeIntegerSet_vertical_card (S : Finset (ℤ × ℤ)) :
    ((rationalizeIntegerSet S).image Prod.snd).card = (S.image Prod.snd).card := by
  unfold rationalizeIntegerSet
  rw [Finset.image_image]
  change (S.image (fun z => (z.2 : ℚ))).card = _
  rw [show (fun z : ℤ × ℤ => (z.2 : ℚ)) =
      (fun n : ℤ => (n : ℚ)) ∘ Prod.snd by rfl,← Finset.image_image]
  exact Finset.card_image_of_injective _ Int.cast_injective

theorem rationalizeIntegerSet_slope_card (S : Finset (ℤ × ℤ)) (r : ℚ) :
    ((rationalizeIntegerSet S).image (projection (r : Slope))).card =
      (S.image (fun z => (r.den : ℤ)*z.1+r.num*z.2)).card := by
  have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hf : Function.Injective (fun n : ℤ => (n : ℚ)/(r.den : ℚ)) := by
    intro x y he
    apply (Int.cast_injective (α := ℚ))
    have h := congrArg (fun q : ℚ => q*(r.den : ℚ)) he
    simpa only [div_mul_cancel₀ _ hden] using h
  have himg : (rationalizeIntegerSet S).image (projection (r : Slope)) =
      (S.image (fun z => (r.den : ℤ)*z.1+r.num*z.2)).image
        (fun n : ℤ => (n : ℚ)/(r.den : ℚ)) := by
    unfold rationalizeIntegerSet
    simp only [Finset.image_image]
    congr 1
    funext z
    simp only [projection,Function.comp_def,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    have hn : (r.num : ℚ) = r*(r.den : ℚ) :=
      (div_eq_iff hden).mp (Rat.num_div_den r)
    rw [hn]
    field_simp
    <;> ring
  rw [himg]
  exact Finset.card_image_of_injective _ hf

theorem ordinary_integer_set_bound (R : Finset ℚ)
    (hR : ValidSlopeSystem (R.image (fun r : ℚ => (r : Slope))) ⊤)
    (β : ℝ) (hb : OrdinaryAdmissible (R.image (fun r : ℚ => (r : Slope))) ⊤ β)
    (S : Finset (ℤ × ℤ)) (hS : S.Nonempty) (M : ℝ)
    (hinputs : ∀ r ∈ R,
      Real.log ((S.image (fun z => (r.den : ℤ)*z.1+r.num*z.2)).card : ℝ) ≤ M) :
    Real.log ((S.image Prod.snd).card : ℝ) ≤ β*M := by
  rw [← rationalizeIntegerSet_vertical_card S]
  apply ordinary_finite_set_bound _ hR β hb (rationalizeIntegerSet S) (hS.image _) M
  intro r hr
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
  rw [rationalizeIntegerSet_slope_card]
  exact hinputs q hq

end SumDifference.Homogenization
