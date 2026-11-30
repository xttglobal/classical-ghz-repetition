/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.Homogenization
import Foundations.Entropy.ProjectiveSlopes
import SumDifference.LatticePassage

noncomputable section
open scoped BigOperators Classical
open Foundations.Entropy Foundations.Entropy.FiniteLaw SumDifference.LatticeMesh
namespace SumDifference.Homogenization

def integerSlope (u : ℤ × ℤ) : Slope :=
  if u.1 = 0 then ⊤ else (((u.2 : ℚ)/(u.1 : ℚ) : ℚ) : Slope)

def integerToRational (z : ℤ × ℤ) : ℚ × ℚ := ((z.1 : ℚ),(z.2 : ℚ))

theorem integerToRational_injective : Function.Injective integerToRational := by
  intro u v he
  apply Prod.ext
  · exact (Int.cast_injective (α := ℚ)) (congrArg Prod.fst he)
  · exact (Int.cast_injective (α := ℚ)) (congrArg Prod.snd he)

theorem integerSlope_row_factor (u : ℤ × ℤ) (hu : u ≠ (0,0)) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ z : ℤ × ℤ,
      c*projection (integerSlope u) (integerToRational z) =
        ((latticeIntegerRow u.1 u.2 z : ℤ) : ℚ) := by
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := by intro hy; exact hu (Prod.ext hx hy)
    refine ⟨(u.2 : ℚ),by exact_mod_cast hy,?_⟩
    intro z
    simp only [integerSlope,if_pos hx,projection,integerToRational,latticeIntegerRow,hx,
      zero_mul,zero_add,Int.cast_mul,if_true]
  · have hxQ : (u.1 : ℚ) ≠ 0 := by exact_mod_cast hx
    refine ⟨(u.1 : ℚ),hxQ,?_⟩
    intro z
    simp only [integerSlope,if_neg hx,projection,integerToRational,latticeIntegerRow,
      Int.cast_add,Int.cast_mul]
    field_simp
    <;> ring

theorem integerSlope_row_entropy (p : FiniteLaw (ℤ × ℤ)) (u : ℤ × ℤ) (hu : u ≠ (0,0)) :
    projEntropy (FiniteLaw.map integerToRational p) (integerSlope u) =
      entropy (FiniteLaw.map (latticeIntegerRow u.1 u.2) p) := by
  obtain ⟨c,hc,hfactor⟩ := integerSlope_row_factor u hu
  have hs := entropy_scale (FiniteLaw.map (projection (integerSlope u))
    (FiniteLaw.map integerToRational p)) c hc
  have hi := entropy_map_of_injective (fun n : ℤ => (n : ℚ))
    (FiniteLaw.map (latticeIntegerRow u.1 u.2) p) Int.cast_injective
  simp only [FiniteLaw.map_comp] at hs hi
  have heq : (fun x : ℚ => c*x) ∘ projection (integerSlope u) ∘ integerToRational =
      (fun n : ℤ => (n : ℚ)) ∘ latticeIntegerRow u.1 u.2 := by
    funext z
    exact hfactor z
  rw [heq] at hs
  simpa only [projEntropy,FiniteLaw.map_comp] using hs.symm.trans hi

theorem integerRows_maxInputEntropy (R : Finset (ℤ × ℤ)) (hR : R.Nonempty)
    (hRows : ∀ u ∈ R, u ≠ (0,0)) (p : FiniteLaw (ℤ × ℤ)) :
    maxInputEntropy (R.image integerSlope) (FiniteLaw.map integerToRational p) =
      R.sup' hR (fun u => entropy (FiniteLaw.map (latticeIntegerRow u.1 u.2) p)) := by
  apply le_antisymm
  · apply maxInputEntropy_le _ _ (hR.image integerSlope)
    intro r hr
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    rw [integerSlope_row_entropy p u (hRows u hu)]
    exact Finset.le_sup' (fun v : ℤ × ℤ => entropy (FiniteLaw.map (latticeIntegerRow v.1 v.2) p)) hu
  · apply Finset.sup'_le
    intro u hu
    rw [← integerSlope_row_entropy p u (hRows u hu)]
    exact projEntropy_le_max _ _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩)

theorem integerBalancedValid_of_balanced (R : Finset (ℤ × ℤ)) (hR : R.Nonempty)
    (hRows : ∀ v ∈ R, v ≠ (0,0)) (u : ℤ × ℤ) (hu : u ≠ (0,0)) (β : ℝ)
    (hb : BalancedAdmissible (R.image integerSlope) (integerSlope u) β) :
    integerBalancedValid R hR u β := by
  intro p
  have h := hb (FiniteLaw.map integerToRational p)
  rw [entropy_map_of_injective _ _ integerToRational_injective,
    integerSlope_row_entropy p u hu,integerRows_maxInputEntropy R hR hRows p] at h
  simpa only [add_comm] using h

theorem primitive_integerRow_nonzero (u : ℤ × ℤ) (hu : Int.gcd u.1 u.2 = 1) :
    u ≠ (0,0) := by
  intro he
  simp [he] at hu

theorem SD_integer_balanced (R : Finset (ℤ × ℤ)) (hR : R.Nonempty)
    (hRows : ∀ v ∈ R, v ≠ (0,0)) (u : ℤ × ℤ) (hu : u ≠ (0,0))
    (hvalid : ValidSlopeSystem (R.image integerSlope) (integerSlope u)) :
    integerBalancedValid R hR u (SD (R.image integerSlope) (integerSlope u) hvalid) :=
  integerBalancedValid_of_balanced R hR hRows u hu _
    (SD_balanced_admissible _ _ hvalid)

theorem SD_gaussian_balanced (R : Finset (ℤ × ℤ)) (hR : R.Nonempty)
    (hRows : ∀ v ∈ R, Int.gcd v.1 v.2 = 1)
    (u : ℤ × ℤ) (hu : Int.gcd u.1 u.2 = 1)
    (hvalid : ValidSlopeSystem (R.image integerSlope) (integerSlope u))
    (G : SumDifference.GaussianEntropy.NondegenerateGaussianPair) :
    SumDifference.GaussianEntropy.balancedEntropy G.law (R.image realRowOfInteger)
      (hR.image realRowOfInteger) (realRowOfInteger u)
      (SD (R.image integerSlope) (integerSlope u) hvalid) ≤ 0 :=
  integer_entropy_inequality_extends_to_gaussian R hR hRows u hu _
    (SD_integer_balanced R hR (fun v hv => primitive_integerRow_nonzero v (hRows v hv))
      u (primitive_integerRow_nonzero u hu) hvalid) G

end SumDifference.Homogenization
