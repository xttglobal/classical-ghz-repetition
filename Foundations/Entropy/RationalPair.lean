/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Entropy.FiniteConditional

/-! Rational-valued pairs with arbitrary real weights and exact denominator clearing.

The proof of Theorem 1.1 of the companion paper *Lower bounds for sum–difference exponents*
uses the change (V,W) to (V,bV+aW); Remark 1.11 there distinguishes nonzero
discrete dilation from differential scaling. -/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace Foundations.Entropy
open FiniteLaw

abbrev Slope := WithTop ℚ

def projection : Slope → ℚ × ℚ → ℚ
  | ⊤, z => z.2
  | (r : ℚ), z => z.1 + r * z.2

def projEntropy (p : FiniteLaw (ℚ × ℚ)) (r : Slope) : ℝ := entropy (map (projection r) p)

theorem entropy_scale (p : FiniteLaw ℚ) (c : ℚ) (hc : c ≠ 0) :
    entropy (map (fun x => c * x) p) = entropy p :=
  entropy_map_of_injective _ _ (fun _ _ h => mul_left_cancel₀ hc h)

@[simp] theorem entropy_scale_zero (p : FiniteLaw ℚ) :
    entropy (map (fun x => (0 : ℚ) * x) p) = 0 := by simp

def scalePair (c : ℚ) (z : ℚ × ℚ) : ℚ × ℚ := (c * z.1, c * z.2)

theorem scalePair_injective (c : ℚ) (hc : c ≠ 0) : Function.Injective (scalePair c) := by
  intro z w h
  exact Prod.ext (mul_left_cancel₀ hc (congrArg Prod.fst h))
    (mul_left_cancel₀ hc (congrArg Prod.snd h))

theorem entropy_pair_transform (p : FiniteLaw (ℚ × ℚ)) (f : ℚ × ℚ → ℚ × ℚ)
    (hf : Set.InjOn f (p.support : Set (ℚ × ℚ))) : entropy (map f p) = entropy p :=
  entropy_map_of_injOn f p hf

theorem entropy_scalePair (p : FiniteLaw (ℚ × ℚ)) (c : ℚ) (hc : c ≠ 0) :
    entropy (map (scalePair c) p) = entropy p :=
  entropy_map_of_injective _ _ (scalePair_injective c hc)

theorem projection_scalePair (r : Slope) (c : ℚ) (z : ℚ × ℚ) :
    projection r (scalePair c z) = c * projection r z := by
  induction r using WithTop.recTopCoe <;> simp [projection, scalePair] <;> ring

theorem projEntropy_scalePair (p : FiniteLaw (ℚ × ℚ)) (c : ℚ) (hc : c ≠ 0)
    (r : Slope) : projEntropy (map (scalePair c) p) r = projEntropy p r := by
  unfold projEntropy
  rw [map_comp]
  have h : projection r ∘ scalePair c = (fun x => c * x) ∘ projection r := by
    funext z; exact projection_scalePair r c z
  rw [h, ← map_comp, entropy_scale _ c hc]

/-- The determinant of this triangular coordinate change is the nonzero coefficient a. -/
theorem entropy_triangular (p : FiniteLaw (ℚ × ℚ)) (a b : ℚ) (ha : a ≠ 0) :
    entropy (map (fun z => (z.1, b * z.1 + a * z.2)) p) = entropy p := by
  apply entropy_map_of_injective
  intro z w h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  apply Prod.ext h1
  apply mul_left_cancel₀ ha
  rw [h1] at h2
  exact add_left_cancel h2

/-- One positive integer clears every coordinate denominator on a finite rational support. -/
theorem exists_denominator (A : Finset (ℚ × ℚ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ z ∈ A, ∃ u v : ℤ,
      (D : ℚ) * z.1 = u ∧ (D : ℚ) * z.2 = v := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert z A hz ih =>
    obtain ⟨D, hD, hA⟩ := ih
    refine ⟨D * (z.1.den * z.2.den), Nat.mul_pos hD (Nat.mul_pos z.1.den_pos z.2.den_pos), ?_⟩
    intro w hw
    rcases mem_insert.mp hw with he | hw
    · subst w
      refine ⟨(D : ℤ) * z.2.den * z.1.num, (D : ℤ) * z.1.den * z.2.num, ?_, ?_⟩
      · push_cast
        calc
          _ = (D : ℚ) * z.2.den * ((z.1.den : ℚ) * z.1) := by ring
          _ = _ := by rw [Rat.den_mul_eq_num]
      · push_cast
        calc
          _ = (D : ℚ) * z.1.den * ((z.2.den : ℚ) * z.2) := by ring
          _ = _ := by rw [Rat.den_mul_eq_num]
    · obtain ⟨u,v,hu,hv⟩ := hA w hw
      refine ⟨(z.1.den * z.2.den : ℕ) * u, (z.1.den * z.2.den : ℕ) * v, ?_, ?_⟩
      · push_cast
        calc
          _ = (z.1.den : ℚ) * z.2.den * ((D : ℚ) * w.1) := by ring
          _ = _ := by rw [hu]
      · push_cast
        calc
          _ = (z.1.den : ℚ) * z.2.den * ((D : ℚ) * w.2) := by ring
          _ = _ := by rw [hv]

/-- A single scale clears the support while preserving joint and every projected entropy. -/
theorem denominator_clearing (p : FiniteLaw (ℚ × ℚ)) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z ∈ (map (scalePair D) p).support, ∃ u v : ℤ, z = ((u : ℚ), (v : ℚ))) ∧
      entropy (map (scalePair D) p) = entropy p ∧
      ∀ r : Slope, projEntropy (map (scalePair D) p) r = projEntropy p r := by
  classical
  obtain ⟨D,hD,hA⟩ := exists_denominator p.support
  have hq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  refine ⟨D,hD,?_,entropy_scalePair p D hq,fun r => projEntropy_scalePair p D hq r⟩
  intro z hz
  simp only [support_map, mem_image] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  obtain ⟨u,v,hu,hv⟩ := hA w hw
  exact ⟨u,v,Prod.ext hu hv⟩

/-- Denominator clearing also supplies an integer-valued law whose rational
embedding has the scaled law, with no restriction on its real atom weights. -/
theorem integer_denominator_clearing (p : FiniteLaw (ℚ × ℚ)) :
    ∃ (D : ℕ) (q : FiniteLaw (ℤ × ℤ)), 0 < D ∧
      map (fun z : ℤ × ℤ => ((z.1 : ℚ), (z.2 : ℚ))) q = map (scalePair D) p ∧
      entropy q = entropy p ∧
      ∀ r : Slope, entropy (map (fun z : ℤ × ℤ =>
        projection r ((z.1 : ℚ), (z.2 : ℚ))) q) = projEntropy p r := by
  obtain ⟨D,hD,hint,hent,hproj⟩ := denominator_clearing p
  let scaled := map (scalePair D) p
  let floorPair : ℚ × ℚ → ℤ × ℤ := fun z => (⌊z.1⌋, ⌊z.2⌋)
  let embed : ℤ × ℤ → ℚ × ℚ := fun z => (z.1, z.2)
  let q := map floorPair scaled
  have he : map embed q = scaled := by
    rw [map_comp]
    calc
      _ = map id scaled := by
        apply FiniteLaw.map_congr
        intro z hz
        obtain ⟨u,v,rfl⟩ := hint z hz
        simp [embed, floorPair, Function.comp_def]
      _ = _ := map_id _
  have hi : Function.Injective embed := by
    intro z w h
    apply Prod.ext
    · have hh := congrArg Prod.fst h
      dsimp [embed] at hh
      exact_mod_cast hh
    · have hh := congrArg Prod.snd h
      dsimp [embed] at hh
      exact_mod_cast hh
  refine ⟨D,q,hD,he,?_,?_⟩
  · rw [← entropy_map_of_injective embed q hi, he]
    exact hent
  · intro r
    change entropy (map (projection r ∘ embed) q) = _
    rw [← map_comp, he]
    exact hproj r

end Foundations.Entropy
