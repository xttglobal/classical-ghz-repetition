/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.IntegerBalanced
import SumDifference.GaussianOptimizer
import SumDifference.LatticeArithmetic

noncomputable section
open scoped Classical BigOperators
open Foundations.Entropy Foundations.Entropy.FiniteLaw Foundations.Entropy.RationalGL2
open SumDifference.GaussianEntropy SumDifference.LatticeMesh SumDifference.Homogenization Entropy
namespace SumDifference.GaussianLower

def standardIntegerRows : Finset (ℤ × ℤ) := {(1,0),(0,1),(1,1)}

theorem standardIntegerRows_nonempty : standardIntegerRows.Nonempty := by
  simp [standardIntegerRows]

theorem standardIntegerRows_primitive : ∀ v ∈ standardIntegerRows, Int.gcd v.1 v.2 = 1 := by
  intro v hv
  simp only [standardIntegerRows,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> norm_num

theorem standardIntegerRows_slopes : standardIntegerRows.image integerSlope = standardInputs := by
  norm_num [standardIntegerRows,integerSlope,standardInputs,Finset.image_insert,
    Finset.image_singleton]
  ext r
  simp [or_left_comm,or_comm,or_assoc]

theorem standard_gaussian_balanced (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hcop : Int.gcd a b = 1) (G : NondegenerateGaussianPair) :
    gaussianObjective G (a : ℝ) (b : ℝ)
      (SD standardInputs (((a : ℚ)/(b : ℚ)) : Slope)
        (standard_valid a b (by exact_mod_cast ha) (by exact_mod_cast hb)
          (by exact_mod_cast sub_ne_zero.mpr hab))) ≤ 0 := by
  have hs : integerSlope (b,a) = (((a : ℚ)/(b : ℚ)) : Slope) := by
    simp [integerSlope,hb]
  have hv : ValidSlopeSystem (standardIntegerRows.image integerSlope) (integerSlope (b,a)) := by
    rw [standardIntegerRows_slopes,hs]
    exact standard_valid a b (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast sub_ne_zero.mpr hab)
  have hp : Int.gcd (b,a).1 (b,a).2 = 1 := by simpa only [Int.gcd_comm] using hcop
  have h := SD_gaussian_balanced standardIntegerRows standardIntegerRows_nonempty
    standardIntegerRows_primitive (b,a) hp hv G
  simp only [SD,standardIntegerRows_slopes,hs] at h
  simpa [SD,balancedEntropy,maxProjectedEntropy,standardIntegerRows,projectedEntropy,
    realRowOfInteger,rowProjection,gaussianObjective,Finset.sup'_insert] using h

theorem ordinary_SD_gaussian_lower (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hcop : Int.gcd a b = 1) :
    gaussianThreshold (a : ℝ) (b : ℝ) ≤
      SD standardInputs (((a : ℚ)/(b : ℚ)) : Slope)
        (standard_valid a b (by exact_mod_cast ha) (by exact_mod_cast hb)
          (by exact_mod_cast sub_ne_zero.mpr hab)) := by
  let β := SD standardInputs (((a : ℚ)/(b : ℚ)) : Slope)
    (standard_valid a b (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast sub_ne_zero.mpr hab))
  have h := standard_gaussian_balanced a b ha hb hab hcop (gaussianPair Covariance.hexagonal (0,0))
  have hnz : (a : ℝ) ≠ 0 ∨ (b : ℝ) ≠ 0 := Or.inl (by exact_mod_cast ha)
  have he := twice_gaussianObjective (gaussianPair Covariance.hexagonal (0,0)) hnz β
  rw [gaussianPair_covariance] at he
  have hQ : 3 ≤ hexagonalForm (a : ℝ) (b : ℝ) := by
    have hi := LatticeArithmetic.hexagonal_integer_ge_three a b ha hb hab
    unfold hexagonalForm
    exact_mod_cast hi
  have hd := gaussianThreshold_log_pos hQ
  have hh : (2-β)*Real.log (hexagonalForm (a : ℝ) (b : ℝ))+
      (β-1)*Real.log (3/4 : ℝ) ≤ 0 := by
    have hx : Covariance.hexagonal.balancedObjective (a : ℝ) (b : ℝ) β =
        (2-β)*Real.log (hexagonalForm (a : ℝ) (b : ℝ))+
          (β-1)*Real.log (3/4 : ℝ) := by
      unfold Covariance.balancedObjective Covariance.objective
      rw [Covariance.hexagonal_variance,Covariance.hexagonal_det]
      norm_num [Covariance.maxVariance,Covariance.hexagonal]
    rw [hx] at he
    change gaussianObjective _ _ _ β ≤ 0 at h
    linarith
  have hl : Real.log (3/4 : ℝ) = -Real.log (4/3 : ℝ) := by
    rw [show (3/4 : ℝ) = (4/3 : ℝ)⁻¹ by norm_num,Real.log_inv]
  rw [hl] at hh
  have hlog : Real.log ((4/3 : ℝ)*hexagonalForm (a : ℝ) (b : ℝ)) =
      Real.log (4/3 : ℝ)+Real.log (hexagonalForm (a : ℝ) (b : ℝ)) :=
    Real.log_mul (by norm_num) (by linarith)
  unfold gaussianThreshold
  change 2-Real.log (4/3 : ℝ)/Real.log ((4/3 : ℝ)*hexagonalForm (a : ℝ) (b : ℝ)) ≤ β
  have hequiv := (le_div_iff₀ hd).mpr
    (show (2-β)*Real.log ((4/3 : ℝ)*hexagonalForm (a : ℝ) (b : ℝ)) ≤ Real.log (4/3 : ℝ) by
      rw [hlog]; nlinarith)
  linarith

end SumDifference.GaussianLower
