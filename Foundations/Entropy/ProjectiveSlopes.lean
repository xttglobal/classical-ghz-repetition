/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Entropy.OrdinarySD
import Foundations.Entropy.ProjectiveCore

/-! Ordinary projective covariance and the triangular/three-input normalizations
used in the proofs of Theorem 1.1 and Corollary 1.12 of
the companion paper *Lower bounds for sum–difference exponents*. -/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace Foundations.Entropy
open FiniteLaw
namespace RationalGL2

/-- Pushforward by an invertible rational matrix preserves joint entropy. -/
theorem entropy_map_pair (A : RationalGL2) (p : FiniteLaw (ℚ × ℚ)) :
    entropy (map A.pair p) = entropy p := entropy_map_of_injective _ _ A.pair_bijective.1

theorem projEntropy_map_pair (A : RationalGL2) (p : FiniteLaw (ℚ × ℚ)) (r : Slope) :
    projEntropy (map A.pair p) r = projEntropy p (A.slope r) := by
  unfold projEntropy
  rw [map_comp]
  have he : projection r ∘ A.pair = (fun x => A.factor r * x) ∘ projection (A.slope r) := by
    funext z
    exact A.projection_pair r z
  rw [he, ← map_comp, entropy_scale _ _ (A.factor_ne_zero r)]

theorem maxInputEntropy_map_pair (A : RationalGL2) (R : Finset Slope) (p : FiniteLaw (ℚ × ℚ)) :
    maxInputEntropy R (map A.pair p) = maxInputEntropy (R.image A.slope) p := by
  by_cases hR : R.Nonempty
  · apply le_antisymm
    · apply maxInputEntropy_le _ _ hR
      intro r hr
      rw [projEntropy_map_pair]
      exact projEntropy_le_max _ _ (mem_image_of_mem A.slope hr)
    · apply maxInputEntropy_le _ _ (hR.image A.slope)
      intro r hr
      simp only [mem_image] at hr
      obtain ⟨s,hs,rfl⟩ := hr
      rw [← projEntropy_map_pair]
      exact projEntropy_le_max _ _ hs
  · have he : R = ∅ := not_nonempty_iff_eq_empty.mp hR
    simp [he,maxInputEntropy]

theorem map_pair_inverse (A : RationalGL2) (p : FiniteLaw (ℚ × ℚ)) :
    map A.pair (map A⁻¹.pair p) = p := by
  rw [map_comp]
  have he : A.pair ∘ A⁻¹.pair = id := by funext z; rw [Function.comp_apply, ← pair_mul, mul_inv, pair_one]; rfl
  rw [he, FiniteLaw.map_id]

theorem map_pair_bijective (A : RationalGL2) :
    Function.Bijective (map A.pair : FiniteLaw (ℚ × ℚ) → FiniteLaw (ℚ × ℚ)) := by
  have h1 : Function.LeftInverse (map A⁻¹.pair) (map A.pair) := by
    intro p
    rw [map_comp]
    have he : A⁻¹.pair ∘ A.pair = id := by funext z; rw [Function.comp_apply, ← pair_mul, inv_mul, pair_one]; rfl
    rw [he, FiniteLaw.map_id]
  exact ⟨h1.injective, Function.RightInverse.surjective (map_pair_inverse A)⟩

/-- Ordinary admissibility is transported over all joint laws by a bijection. -/
theorem ordinaryAdmissible_covariance (A : RationalGL2) (R : Finset Slope) (s : Slope) (b : ℝ) :
    OrdinaryAdmissible R s b ↔ OrdinaryAdmissible (R.image A.slope) (A.slope s) b := by
  constructor
  · intro h p
    have hp := h (map A.pair p)
    simpa only [projEntropy_map_pair,maxInputEntropy_map_pair] using hp
  · intro h p
    obtain ⟨q,rfl⟩ := A.map_pair_bijective.2 p
    simpa only [projEntropy_map_pair,maxInputEntropy_map_pair] using h q

@[simp] theorem card_image_slopes (A : RationalGL2) (R : Finset Slope) :
    (R.image A.slope).card = R.card := card_image_of_injective _ A.slope_bijective.1

theorem valid_image_slopes (A : RationalGL2) (R : Finset Slope) (s : Slope) (h : ValidSlopeSystem R s) :
    ValidSlopeSystem (R.image A.slope) (A.slope s) := by
  constructor
  · simpa using h.1
  · intro hs
    simp only [mem_image] at hs
    obtain ⟨r,hr,he⟩ := hs
    exact h.2 (A.slope_bijective.1 he ▸ hr)

theorem SD_covariance (A : RationalGL2) (R : Finset Slope) (s : Slope) (h : ValidSlopeSystem R s) :
    SD R s h = SD (R.image A.slope) (A.slope s) (A.valid_image_slopes R s h) := by
  unfold SD
  congr 1
  ext b
  exact A.ordinaryAdmissible_covariance R s b

/-- The triangular matrix in the proof of Theorem 1.1 has determinant a. -/
def triangular (a b : ℚ) (ha : a ≠ 0) : RationalGL2 := ⟨1,0,b,a,by simpa using ha⟩

@[simp] theorem triangular_zero (a b : ℚ) (ha) :
    (triangular a b ha).slope ((0 : ℚ) : Slope) = (0 : ℚ) := by
  simp [triangular,slope,rowSlope,row,slopeRow]

theorem triangular_pole (a b : ℚ) (ha) (hb : b ≠ 0) :
    (triangular a b ha).slope ((-1/b : ℚ) : Slope) = ⊤ := by
  simp [triangular,slope,rowSlope,row,slopeRow,hb]

theorem triangular_one (a b : ℚ) (ha : a ≠ 0) (hab : a-b ≠ 0) :
    (triangular a b ha).slope ((1/(a-b) : ℚ) : Slope) = (1 : ℚ) := by
  have hu : (1 : ℚ) + 1/(a-b)*b = a/(a-b) := by field_simp; ring
  have hn : (1 : ℚ) + 1/(a-b)*b ≠ 0 := by rw [hu]; exact div_ne_zero ha hab
  simp only [triangular,slope,row,slopeRow,rowSlope, mul_one,mul_zero,zero_add, if_neg hn]
  congr 1
  rw [hu]
  field_simp

@[simp] theorem triangular_top (a b : ℚ) (ha) (hb : b ≠ 0) :
    (triangular a b ha).slope ⊤ = (a/b : ℚ) := by
  simp [triangular,slope,rowSlope,row,slopeRow,hb]

def triangularInputs (a b : ℚ) : Finset Slope := {((0 : ℚ) : Slope),((-1/b : ℚ) : Slope),((1/(a-b) : ℚ) : Slope)}
def standardInputs : Finset Slope := {((0 : ℚ) : Slope),((1 : ℚ) : Slope),⊤}

theorem triangular_inputs_image (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a-b ≠ 0) :
    (triangularInputs a b).image (triangular a b ha).slope = standardInputs := by
  simp only [triangularInputs,image_insert,image_singleton]
  rw [triangular_zero,triangular_pole a b ha hb,triangular_one a b ha hab]
  ext r
  simp [standardInputs,or_left_comm,or_comm,or_assoc]

theorem triangular_inputs_distinct (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a-b ≠ 0) :
    ((0 : ℚ) : Slope) ≠ (-1/b : ℚ) ∧ ((0 : ℚ) : Slope) ≠ (1/(a-b) : ℚ) ∧
      ((-1/b : ℚ) : Slope) ≠ (1/(a-b) : ℚ) := by
  have h0 := triangular_zero a b ha
  have hp := triangular_pole a b ha hb
  have h1 := triangular_one a b ha hab
  constructor
  · intro h; have hh := congrArg (triangular a b ha).slope h; rw [h0,hp] at hh; simp at hh
  constructor
  · intro h; have hh := congrArg (triangular a b ha).slope h; rw [h0,h1] at hh; norm_num at hh
  · intro h; have hh := congrArg (triangular a b ha).slope h; rw [hp,h1] at hh; simp at hh

theorem triangular_valid (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a-b ≠ 0) :
    ValidSlopeSystem (triangularInputs a b) ⊤ := by
  have hc : (triangularInputs a b).card = 3 := by
    rw [← card_image_slopes (triangular a b ha), triangular_inputs_image a b ha hb hab]
    norm_num [standardInputs]
  exact ⟨by omega, by simp [triangularInputs]⟩

theorem triangular_ordinaryAdmissible (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a-b ≠ 0) (t : ℝ) :
    OrdinaryAdmissible (triangularInputs a b) ⊤ t ↔ OrdinaryAdmissible standardInputs (a/b : ℚ) t := by
  simpa only [triangular_inputs_image a b ha hb hab,triangular_top a b ha hb] using
    (triangular a b ha).ordinaryAdmissible_covariance (triangularInputs a b) ⊤ t

theorem standard_valid (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a-b ≠ 0) :
    ValidSlopeSystem standardInputs (a/b : ℚ) := by
  simpa only [triangular_inputs_image a b ha hb hab,triangular_top a b ha hb] using
    (triangular a b ha).valid_image_slopes _ _ (triangular_valid a b ha hb hab)

theorem triangular_SD (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a-b ≠ 0) :
    SD (triangularInputs a b) ⊤ (triangular_valid a b ha hb hab) =
      SD standardInputs (a/b : ℚ) (standard_valid a b ha hb hab) := by
  unfold SD
  congr 1
  ext t
  exact triangular_ordinaryAdmissible a b ha hb hab t


/-- Distinct normalized rows have nonzero determinant, including infinity. -/
def slopeDet (r t : Slope) : ℚ := (slopeRow r).1*(slopeRow t).2-(slopeRow r).2*(slopeRow t).1

theorem slopeDet_ne_zero (r t : Slope) (hrt : r ≠ t) : slopeDet r t ≠ 0 := by
  induction r using WithTop.recTopCoe <;> induction t using WithTop.recTopCoe <;>
    simp_all [slopeDet,slopeRow,sub_ne_zero,ne_comm]

/-- This explicit matrix sends its two distinguished rows to zero and infinity. -/
def normalizationBase (r t : Slope) (hrt : r ≠ t) : RationalGL2 :=
  ⟨(slopeRow t).2,(slopeRow r).2,-(slopeRow t).1,-(slopeRow r).1,by
    have hh := slopeDet_ne_zero r t hrt
    have he : (slopeRow t).2 * -(slopeRow r).1 - (slopeRow r).2 * -(slopeRow t).1 = -slopeDet r t := by
      dsimp [slopeDet]; ring
    rw [he]
    exact neg_ne_zero.mpr hh⟩

theorem normalizationBase_row_left (r t : Slope) (hrt) :
    (normalizationBase r t hrt).row (slopeRow r) = (slopeDet r t,0) := by
  ext <;> dsimp [normalizationBase,row,slopeDet] <;> ring

theorem normalizationBase_row_right (r t : Slope) (hrt) :
    (normalizationBase r t hrt).row (slopeRow t) = (0,-slopeDet r t) := by
  ext <;> dsimp [normalizationBase,row,slopeDet] <;> ring

@[simp] theorem normalizationBase_left (r t : Slope) (hrt) :
    (normalizationBase r t hrt).slope r = ((0 : ℚ) : Slope) := by
  rw [slope,normalizationBase_row_left]
  simp [rowSlope,slopeDet_ne_zero r t hrt]

@[simp] theorem normalizationBase_right (r t : Slope) (hrt) :
    (normalizationBase r t hrt).slope t = ⊤ := by
  rw [slope,normalizationBase_row_right]
  simp [rowSlope]

def diagonal (k : ℚ) (hk : k ≠ 0) : RationalGL2 := ⟨1,0,0,k,by simpa using hk⟩

@[simp] theorem diagonal_finite (k : ℚ) (hk) (r : ℚ) :
    (diagonal k hk).slope (r : Slope) = ((k*r : ℚ) : Slope) := by
  simp [diagonal,slope,row,slopeRow,rowSlope,mul_comm]

@[simp] theorem diagonal_top (k : ℚ) (hk) : (diagonal k hk).slope ⊤ = ⊤ := by
  simp [diagonal,slope,row,slopeRow,rowSlope]

/-- Three distinct slopes admit a constructed rational projective normalization. -/
theorem exists_three_normalization (r s t : Slope) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    ∃ A : RationalGL2, A.slope r = ((0 : ℚ) : Slope) ∧
      A.slope s = ((1 : ℚ) : Slope) ∧ A.slope t = ⊤ := by
  let B := normalizationBase r t hrt
  have h0 : B.slope r = ((0 : ℚ) : Slope) := normalizationBase_left r t hrt
  have ht : B.slope t = ⊤ := normalizationBase_right r t hrt
  have hs_top : B.slope s ≠ ⊤ := fun he => hst (B.slope_bijective.1 (he.trans ht.symm))
  obtain ⟨q,hq⟩ := WithTop.ne_top_iff_exists.mp hs_top
  have hq0 : q ≠ 0 := by
    intro he
    have hs0 : B.slope s = B.slope r := by rw [h0, ← hq, he]
    exact hrs (B.slope_bijective.1 hs0).symm
  let C := diagonal q⁻¹ (inv_ne_zero hq0)
  refine ⟨B*C,?_,?_,?_⟩
  · rw [slope_mul,h0]
    simp only [C,diagonal_finite,mul_zero]
  · rw [slope_mul, ← hq]
    simp [C,hq0]
  · rw [slope_mul,ht]
    exact diagonal_top _ _

/-- The fourth distinct slope remains outside the normalized input triple. -/
theorem exists_three_normalization_with_output (r s t u : Slope)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hur : u ≠ r) (hus : u ≠ s) (hut : u ≠ t) :
    ∃ A : RationalGL2, A.slope r = ((0 : ℚ) : Slope) ∧
      A.slope s = ((1 : ℚ) : Slope) ∧ A.slope t = ⊤ ∧ A.slope u ∉ standardInputs := by
  obtain ⟨A,hr,hs,ht⟩ := exists_three_normalization r s t hrs hrt hst
  refine ⟨A,hr,hs,ht,?_⟩
  intro hu
  simp only [standardInputs,mem_insert,mem_singleton] at hu
  rcases hu with h | h | h
  · exact hur (A.slope_bijective.1 (h.trans hr.symm))
  · exact hus (A.slope_bijective.1 (h.trans hs.symm))
  · exact hut (A.slope_bijective.1 (h.trans ht.symm))


/-- Three distinct inputs with a fourth distinct output form a valid ordinary system. -/
theorem triple_valid (r s t u : Slope) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hur : u ≠ r) (hus : u ≠ s) (hut : u ≠ t) : ValidSlopeSystem {r,s,t} u := by
  constructor
  · simp [hrs,hrt,hst]
  · simp [hur,hus,hut]

/-- The constructed normalization gives the exact ordinary exponent identity needed
before applying the numerical three-input corollary. -/
theorem three_input_SD_normalization (r s t u : Slope)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hur : u ≠ r) (hus : u ≠ s) (hut : u ≠ t) :
    ∃ (A : RationalGL2) (hA : ValidSlopeSystem standardInputs (A.slope u)),
      A.slope r = ((0 : ℚ) : Slope) ∧ A.slope s = ((1 : ℚ) : Slope) ∧ A.slope t = ⊤ ∧
      SD {r,s,t} u (triple_valid r s t u hrs hrt hst hur hus hut) = SD standardInputs (A.slope u) hA := by
  obtain ⟨A,hr,hs,ht,hu⟩ := exists_three_normalization_with_output r s t u hrs hrt hst hur hus hut
  have hA : ValidSlopeSystem standardInputs (A.slope u) := ⟨by norm_num [standardInputs],hu⟩
  refine ⟨A,hA,hr,hs,ht,?_⟩
  have he : ({r,s,t} : Finset Slope).image A.slope = standardInputs := by
    simp only [image_insert,image_singleton,hr,hs,ht]
    rfl
  unfold SD
  congr 1
  ext b
  simpa only [he,Set.mem_setOf_eq] using A.ordinaryAdmissible_covariance {r,s,t} u b

end RationalGL2
end Foundations.Entropy
