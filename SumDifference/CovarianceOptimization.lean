/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.GaussianMultipliers

/-! Normalized covariance optimization for Proposition 1.13 of
the companion paper *Lower bounds for sum–difference exponents*.
The optimization is over all covariance entries. Gaussian entropy evaluation
and lattice limits are treated in other modules. -/
noncomputable section
namespace SumDifference
open Entropy

structure Covariance where
  x : ℝ
  y : ℝ
  z : ℝ
  x_pos : 0 < x
  det_pos : 0 < x * y - z ^ 2

namespace Covariance
def det (S : Covariance) : ℝ := S.x * S.y - S.z ^ 2
def variance (S : Covariance) (a b : ℝ) : ℝ :=
  b ^ 2 * S.x + 2 * a * b * S.z + a ^ 2 * S.y
def Normalized (S : Covariance) : Prop :=
  S.x ≤ 1 ∧ S.y ≤ 1 ∧ S.x + 2 * S.z + S.y ≤ 1
def objective (S : Covariance) (a b β : ℝ) : ℝ :=
  (2 - β) * Real.log (S.variance a b) + (β - 1) * Real.log S.det
def hexagonal : Covariance := ⟨1,1,-1/2,by norm_num,by norm_num⟩
@[simp] theorem hexagonal_det : hexagonal.det = 3/4 := by norm_num [det,hexagonal]
@[simp] theorem hexagonal_variance (a b : ℝ) :
    hexagonal.variance a b = hexagonalForm a b := by
  dsimp [variance,hexagonal,hexagonalForm]; ring

theorem y_pos (S : Covariance) : 0 < S.y := by
  have := S.det_pos
  have := S.x_pos
  nlinarith [sq_nonneg S.z]

theorem variance_pos (S : Covariance) {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < S.variance a b := by
  have hx := S.x_pos
  have hd := S.det_pos
  dsimp [variance]
  rcases eq_or_ne a 0 with ha | ha
  · have hb : b ≠ 0 := h.resolve_left (by simpa only [ha, ne_eq, not_true_eq_false, not_false_eq_true])
    rw [ha]
    nlinarith [mul_pos (sq_pos_of_ne_zero hb) hx]
  · have hp := mul_pos (sq_pos_of_ne_zero ha) hd
    have hs := sq_nonneg (b * S.x + a * S.z)
    nlinarith

theorem log_tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log u ≤ Real.log v + u/v - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at h
  linarith

theorem trace_pos (S : Covariance) : 0 < S.x + S.y + S.z := by
  have hx := S.x_pos
  have hy := S.y_pos
  have hd := S.det_pos
  nlinarith [sq_nonneg (S.x - S.y)]

/-- The determinant supporting line follows from two squares and log t ≤ t−1. -/
theorem det_log_tangent (S : Covariance) :
    Real.log S.det ≤ Real.log (3/4 : ℝ) + (4/3 : ℝ) * (S.x + S.y + S.z) - 2 := by
  let t : ℝ := (2/3 : ℝ) * (S.x + S.y + S.z)
  have ht : 0 < t := by dsimp [t]; nlinarith [S.trace_pos]
  have hdet : S.det ≤ (3/4 : ℝ) * t^2 := by
    dsimp [det,t]
    nlinarith [sq_nonneg (S.x-S.y),sq_nonneg (S.x+S.y+4*S.z)]
  have hlog := Real.log_le_log S.det_pos hdet
  rw [Real.log_mul (by norm_num : (3/4 : ℝ) ≠ 0) (pow_ne_zero 2 ht.ne'),Real.log_pow] at hlog
  have htlog := Real.log_le_sub_one_of_pos ht
  dsimp [t,det] at *
  linarith

theorem det_log_tangent_eq (S : Covariance)
    (he : Real.log S.det = Real.log (3/4 : ℝ) + (4/3 : ℝ) * (S.x + S.y + S.z) - 2) :
    S.x = 1 ∧ S.y = 1 ∧ S.z = -1/2 := by
  let t : ℝ := (2/3 : ℝ) * (S.x + S.y + S.z)
  have ht : 0 < t := by dsimp [t]; nlinarith [S.trace_pos]
  have hdet : S.det ≤ (3/4 : ℝ) * t^2 := by
    dsimp [det,t]
    nlinarith [sq_nonneg (S.x-S.y),sq_nonneg (S.x+S.y+4*S.z)]
  have hlog := Real.log_le_log S.det_pos hdet
  rw [Real.log_mul (by norm_num : (3/4 : ℝ) ≠ 0) (pow_ne_zero 2 ht.ne'),Real.log_pow] at hlog
  have ht1 : t = 1 := by
    by_contra hn
    have hh := Real.log_lt_sub_one_of_pos ht hn
    dsimp [t,det] at *
    linarith
  have hdelta : S.det = 3/4 := by
    have hh : Real.log S.det = Real.log (3/4 : ℝ) := by
      dsimp [t] at ht1
      linarith
    exact (Real.log_injOn_pos S.det_pos (by norm_num)) hh
  have hxye : S.x = S.y := by
    dsimp [det,t] at *
    nlinarith [sq_nonneg (S.x-S.y),sq_nonneg (S.x+S.y+4*S.z)]
  have hze : S.x + S.y + 4*S.z = 0 := by
    dsimp [det,t] at *
    nlinarith [sq_nonneg (S.x-S.y),sq_nonneg (S.x+S.y+4*S.z)]
  dsimp [t] at ht1
  constructor
  · linarith
  constructor <;> linarith

/-- The supporting linear functional is nonpositive on the entire feasible set. -/
theorem support_slack_nonpos {a b β : ℝ} (h : a ≠ 0 ∨ b ≠ 0)
    (hlo : 4/3 ≤ β) (hhi : β ≤ 2) (S : Covariance) (hS : S.Normalized) :
    (2-β)*(S.variance a b / hexagonalForm a b-1) +
      (β-1)*((4/3 : ℝ)*(S.x+S.y+S.z)-2) ≤ 0 := by
  have hm := gaussian_multipliers_nonneg h hlo hhi
  have hV := mul_nonpos_of_nonneg_of_nonpos hm.1 (show S.x-1 ≤ 0 by linarith [hS.1])
  have hW := mul_nonpos_of_nonneg_of_nonpos hm.2.1 (show S.y-1 ≤ 0 by linarith [hS.2.1])
  have hT := mul_nonpos_of_nonneg_of_nonpos hm.2.2
    (show S.x+2*S.z+S.y-1 ≤ 0 by linarith [hS.2.2])
  have hid : (2-β)*(S.variance a b / hexagonalForm a b-1) +
      (β-1)*((4/3 : ℝ)*(S.x+S.y+S.z)-2) =
      ((2/3 : ℝ)*(β-1)+(2-β)*(b*(b-a)/hexagonalForm a b))*(S.x-1) +
      ((2/3 : ℝ)*(β-1)+(2-β)*(a*(a-b)/hexagonalForm a b))*(S.y-1) +
      ((2/3 : ℝ)*(β-1)+(2-β)*(a*b/hexagonalForm a b))*(S.x+2*S.z+S.y-1) := by
    unfold variance
    field_simp [ne_of_gt (hexagonalForm_pos h)]
    <;> unfold hexagonalForm
    <;> ring
  linarith

/-- Twice the normalized Gaussian entropy objective has this sharp upper bound. -/
theorem objective_le {a b β : ℝ} (h : a ≠ 0 ∨ b ≠ 0)
    (hlo : 4/3 ≤ β) (hhi : β ≤ 2) (S : Covariance) (hS : S.Normalized) :
    S.objective a b β ≤ (2-β) * Real.log (hexagonalForm a b) +
      (β-1) * Real.log (3/4 : ℝ) := by
  have h1 := mul_le_mul_of_nonneg_left (log_tangent (S.variance_pos h) (hexagonalForm_pos h))
    (show 0 ≤ 2-β by linarith)
  have h2 := mul_le_mul_of_nonneg_left S.det_log_tangent (show 0 ≤ β-1 by linarith)
  have hs := S.support_slack_nonpos h hlo hhi hS
  dsimp [objective]
  linarith

/-- The normalized maximum is attained uniquely, including the endpoints 4/3 and 2. -/
theorem objective_eq_iff {a b β : ℝ} (h : a ≠ 0 ∨ b ≠ 0)
    (hlo : 4/3 ≤ β) (hhi : β ≤ 2) (S : Covariance) (hS : S.Normalized) :
    S.objective a b β = (2-β)*Real.log (hexagonalForm a b) +
      (β-1)*Real.log (3/4 : ℝ) ↔ S.x = 1 ∧ S.y = 1 ∧ S.z = -1/2 := by
  constructor
  · intro he
    have h1 := mul_le_mul_of_nonneg_left (log_tangent (S.variance_pos h) (hexagonalForm_pos h))
      (show 0 ≤ 2-β by linarith)
    have hs := S.support_slack_nonpos h hlo hhi hS
    have hd := S.det_log_tangent
    have hd0 : Real.log S.det = Real.log (3/4 : ℝ)+(4/3 : ℝ)*(S.x+S.y+S.z)-2 := by
      dsimp [objective] at he
      have hw : 0 < β-1 := by linarith
      nlinarith
    exact S.det_log_tangent_eq hd0
  · rintro ⟨hx,hy,hz⟩
    have hv : S.variance a b = hexagonalForm a b := by dsimp [variance,hexagonalForm]; rw [hx,hy,hz]; ring
    have hd : S.det = 3/4 := by norm_num [det,hx,hy,hz]
    simp only [objective,hv,hd]

/-- Largest of the three input variances. -/
def maxVariance (S : Covariance) : ℝ := max S.x (max S.y (S.x+2*S.z+S.y))

theorem maxVariance_pos (S : Covariance) : 0 < S.maxVariance :=
  S.x_pos.trans_le (le_max_left _ _)

def scale (S : Covariance) (c : ℝ) (hc : 0 < c) : Covariance :=
  ⟨c*S.x,c*S.y,c*S.z,mul_pos hc S.x_pos,by
    have he : c*S.x*(c*S.y)-(c*S.z)^2 = c^2*S.det := by dsimp [det]; ring
    rw [he]; exact mul_pos (sq_pos_of_pos hc) S.det_pos⟩

@[simp] theorem scale_det (S : Covariance) (c : ℝ) (hc) :
    (S.scale c hc).det = c^2*S.det := by dsimp [det,scale]; ring
@[simp] theorem scale_variance (S : Covariance) (c : ℝ) (hc) (a b : ℝ) :
    (S.scale c hc).variance a b = c*S.variance a b := by dsimp [variance,scale]; ring

def normalized (S : Covariance) : Covariance := S.scale S.maxVariance⁻¹ (inv_pos.mpr S.maxVariance_pos)

theorem normalized_feasible (S : Covariance) : S.normalized.Normalized := by
  have hM := S.maxVariance_pos
  have hx : S.x ≤ S.maxVariance := le_max_left _ _
  have hy : S.y ≤ S.maxVariance := le_trans (le_max_left _ _) (le_max_right _ _)
  have hz : S.x+2*S.z+S.y ≤ S.maxVariance := le_trans (le_max_right _ _) (le_max_right _ _)
  change S.maxVariance⁻¹*S.x ≤ 1 ∧ S.maxVariance⁻¹*S.y ≤ 1 ∧
    S.maxVariance⁻¹*S.x+2*(S.maxVariance⁻¹*S.z)+S.maxVariance⁻¹*S.y ≤ 1
  rw [inv_mul_eq_div,inv_mul_eq_div]
  constructor
  · exact (div_le_one hM).mpr hx
  constructor
  · exact (div_le_one hM).mpr hy
  · have he : S.x/S.maxVariance+2*(S.maxVariance⁻¹*S.z)+S.y/S.maxVariance =
        (S.x+2*S.z+S.y)/S.maxVariance := by rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]; ring
    rw [he]; exact (div_le_one hM).mpr hz

/-- The covariance formula for twice the full scale-invariant entropy objective. -/
def balancedObjective (S : Covariance) (a b β : ℝ) : ℝ :=
  S.objective a b β - β*Real.log S.maxVariance

theorem balancedObjective_eq_normalized (S : Covariance) {a b β : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    S.balancedObjective a b β = S.normalized.objective a b β := by
  have hM := S.maxVariance_pos
  have hc : S.maxVariance⁻¹ ≠ 0 := inv_ne_zero hM.ne'
  simp only [balancedObjective,objective,normalized,scale_variance,scale_det,
    Real.log_mul hc (S.variance_pos h).ne',
    Real.log_mul (pow_ne_zero 2 hc) (show S.det ≠ 0 from S.det_pos.ne'),Real.log_pow,Real.log_inv]
  ring

/-- The complete covariance inequality for arbitrary positive definite shapes. -/
theorem balancedObjective_le {a b β : ℝ} (h : a ≠ 0 ∨ b ≠ 0)
    (hlo : 4/3 ≤ β) (hhi : β ≤ 2) (S : Covariance) :
    S.balancedObjective a b β ≤ (2-β)*Real.log (hexagonalForm a b)+
      (β-1)*Real.log (3/4 : ℝ) := by
  rw [S.balancedObjective_eq_normalized h]
  exact S.normalized.objective_le h hlo hhi S.normalized_feasible

/-- Equality holds precisely on positive multiples of the hexagonal covariance. -/
theorem balancedObjective_eq_iff {a b β : ℝ} (h : a ≠ 0 ∨ b ≠ 0)
    (hlo : 4/3 ≤ β) (hhi : β ≤ 2) (S : Covariance) :
    S.balancedObjective a b β = (2-β)*Real.log (hexagonalForm a b)+
      (β-1)*Real.log (3/4 : ℝ) ↔
      ∃ c : ℝ, 0 < c ∧ S.x = c ∧ S.y = c ∧ S.z = -c/2 := by
  rw [S.balancedObjective_eq_normalized h,
    S.normalized.objective_eq_iff h hlo hhi S.normalized_feasible]
  change (S.maxVariance⁻¹*S.x = 1 ∧ S.maxVariance⁻¹*S.y = 1 ∧ S.maxVariance⁻¹*S.z = -1/2) ↔ _
  constructor
  · rintro ⟨hx,hy,hz⟩
    refine ⟨S.maxVariance,S.maxVariance_pos,?_,?_,?_⟩
    all_goals field_simp [S.maxVariance_pos.ne'] at hx hy hz
    all_goals linarith
  · rintro ⟨c,hc,hx,hy,hz⟩
    have hM : S.maxVariance = c := by simp [maxVariance,hx,hy,hz]; linarith
    rw [hM,hx,hy,hz]
    constructor
    · exact inv_mul_cancel₀ hc.ne'
    constructor
    · exact inv_mul_cancel₀ hc.ne'
    · field_simp <;> ring

/-- The supremum is attained; this is an unconditional covariance theorem. -/
theorem balancedObjective_isGreatest {a b β : ℝ} (h : a ≠ 0 ∨ b ≠ 0)
    (hlo : 4/3 ≤ β) (hhi : β ≤ 2) :
    IsGreatest (Set.range (fun S : Covariance => S.balancedObjective a b β))
      ((2-β)*Real.log (hexagonalForm a b)+(β-1)*Real.log (3/4 : ℝ)) := by
  constructor
  · refine ⟨hexagonal,?_⟩
    exact (balancedObjective_eq_iff h hlo hhi hexagonal).mpr
      ⟨1,by norm_num,rfl,rfl,by norm_num [hexagonal]⟩
  · rintro v ⟨S,rfl⟩
    exact S.balancedObjective_le h hlo hhi

end Covariance
end SumDifference
