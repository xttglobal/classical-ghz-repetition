/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-! Unimodular real coordinate equivalences and exact Lebesgue-volume transport. -/
noncomputable section
open MeasureTheory
namespace SumDifference.LatticeTransport

def coordinateMap (a b c d : ℝ) : (ℝ×ℝ) →ₗ[ℝ] (ℝ×ℝ) :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![a,b;c,d]

@[simp] theorem coordinateMap_apply (a b c d : ℝ) (z : ℝ×ℝ) :
    coordinateMap a b c d z = (a*z.1+b*z.2,c*z.1+d*z.2) :=
  Matrix.toLin_finTwoProd_apply a b c d z

theorem coordinateMap_det (a b c d : ℝ) :
    LinearMap.det (coordinateMap a b c d) = a*d-b*c := by
  rw [coordinateMap,LinearMap.det_toLin,Matrix.det_fin_two]
  rfl

theorem coordinateMap_preserves_volume (a b c d : ℝ) (h : a*d-b*c = 1) :
    MeasurePreserving (coordinateMap a b c d) (volume.prod volume) (volume.prod volume) := by
  constructor
  · exact (coordinateMap a b c d).continuous_of_finiteDimensional.measurable
  · have hd : LinearMap.det (coordinateMap a b c d) = 1 := by rw [coordinateMap_det,h]
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume.prod volume) (by rw [hd]; norm_num),hd]
    simp

end SumDifference.LatticeTransport

namespace SumDifference.LatticeTransport

def coordinateEquiv (a b c d : ℝ) (h : a*d-b*c = 1) : (ℝ×ℝ) ≃ₗ[ℝ] (ℝ×ℝ) where
  toLinearMap := coordinateMap a b c d
  invFun := coordinateMap d (-b) (-c) a
  left_inv z := by
    change coordinateMap d (-b) (-c) a (coordinateMap a b c d z) = z
    simp only [coordinateMap_apply]
    apply Prod.ext
    · change d*(a*z.1+b*z.2)+(-b)*(c*z.1+d*z.2) = z.1
      calc
        _ = (a*d-b*c)*z.1 := by ring
        _ = z.1 := by rw [h,one_mul]
    · change (-c)*(a*z.1+b*z.2)+a*(c*z.1+d*z.2) = z.2
      calc
        _ = (a*d-b*c)*z.2 := by ring
        _ = z.2 := by rw [h,one_mul]
  right_inv z := by
    change coordinateMap a b c d (coordinateMap d (-b) (-c) a z) = z
    simp only [coordinateMap_apply]
    apply Prod.ext
    · change a*(d*z.1+(-b)*z.2)+b*((-c)*z.1+a*z.2) = z.1
      calc
        _ = (a*d-b*c)*z.1 := by ring
        _ = z.1 := by rw [h,one_mul]
    · change c*(d*z.1+(-b)*z.2)+d*((-c)*z.1+a*z.2) = z.2
      calc
        _ = (a*d-b*c)*z.2 := by ring
        _ = z.2 := by rw [h,one_mul]

def coordinateMeasurableEquiv (a b c d : ℝ) (h : a*d-b*c = 1) : (ℝ×ℝ) ≃ᵐ (ℝ×ℝ) :=
  (coordinateEquiv a b c d h).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

@[simp] theorem coordinateMeasurableEquiv_apply (a b c d : ℝ) (h) (z : ℝ×ℝ) :
    coordinateMeasurableEquiv a b c d h z = (a*z.1+b*z.2,c*z.1+d*z.2) :=
  coordinateMap_apply a b c d z

@[simp] theorem coordinateMeasurableEquiv_symm_apply (a b c d : ℝ) (h) (z : ℝ×ℝ) :
    (coordinateMeasurableEquiv a b c d h).symm z =
      (d*z.1-b*z.2,-c*z.1+a*z.2) := by
  change coordinateMap d (-b) (-c) a z = _
  rw [coordinateMap_apply]
  simp only [neg_mul,sub_eq_add_neg]

theorem coordinateMeasurableEquiv_preserves_volume (a b c d : ℝ) (h) :
    MeasurePreserving (coordinateMeasurableEquiv a b c d h)
      (volume.prod volume) (volume.prod volume) := coordinateMap_preserves_volume a b c d h

end SumDifference.LatticeTransport
