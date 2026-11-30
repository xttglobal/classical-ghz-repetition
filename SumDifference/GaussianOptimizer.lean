/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GaussianMeasureEntropy

/-! The Gaussian supremum and equality theorem (Proposition 1.13 of
the companion paper *Lower bounds for sum–difference exponents*) for all
nondegenerate Gaussian measures, using Radon–Nikodym differential entropy. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SumDifference.GaussianEntropy
open Entropy

/-- The entropy objective of Proposition 1.13. -/
def gaussianObjective (G : NondegenerateGaussianPair) (a b β : ℝ) : ℝ :=
  (2-β)*measureEntropy (G.law.map (rowMap a b)) volume+
    (β-1)*measureEntropy G.law (volume.prod volume)-
    β*max (measureEntropy (G.law.map (rowMap 0 1)) volume)
      (max (measureEntropy (G.law.map (rowMap 1 0)) volume)
        (measureEntropy (G.law.map (rowMap 1 1)) volume))

/-- Exact value of the Gaussian supremum, in the notation of Proposition 1.13. -/
def gaussianOptimum (a b β : ℝ) : ℝ :=
  ((2-β)/2)*Real.log (a^2-a*b+b^2)-((β-1)/2)*Real.log (4/3 : ℝ)

theorem log_max_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log (max u v) = max (Real.log u) (Real.log v) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h,max_eq_right (Real.log_le_log hu h)]
  · rw [max_eq_left h,max_eq_left (Real.log_le_log hv h)]

theorem max_affine_half (c u v : ℝ) :
    max (c+(1/2 : ℝ)*u) (c+(1/2 : ℝ)*v) = c+(1/2 : ℝ)*max u v := by
  rcases le_total u v with h | h
  · rw [max_eq_right h,max_eq_right (show c+(1/2 : ℝ)*u ≤ c+(1/2 : ℝ)*v by linarith)]
  · rw [max_eq_left h,max_eq_left (show c+(1/2 : ℝ)*v ≤ c+(1/2 : ℝ)*u by linarith)]

theorem input_max_entropy (G : NondegenerateGaussianPair) :
    max (measureEntropy (G.law.map (rowMap 0 1)) volume)
      (max (measureEntropy (G.law.map (rowMap 1 0)) volume)
        (measureEntropy (G.law.map (rowMap 1 1)) volume)) =
    (1/2 : ℝ)*Real.log (2*Real.pi*Real.exp 1)+(1/2 : ℝ)*Real.log G.covariance.maxVariance := by
  rw [nondegenerate_projection_entropy G (by norm_num : (0 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0),
    nondegenerate_projection_entropy G (by norm_num : (1 : ℝ) ≠ 0 ∨ (0 : ℝ) ≠ 0),
    nondegenerate_projection_entropy G (by norm_num : (1 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0)]
  simp only [SumDifference.Covariance.variance,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    one_pow,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
  rw [max_affine_half,max_affine_half]
  unfold SumDifference.Covariance.maxVariance
  have hs : 0 < G.covariance.x+2*G.covariance.z+G.covariance.y := by
    simpa [SumDifference.Covariance.variance] using
      G.covariance.variance_pos (by norm_num : (1 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0)
  rw [log_max_pos G.covariance.x_pos (lt_max_iff.mpr (Or.inl G.covariance.y_pos)),
    log_max_pos G.covariance.y_pos hs]

/-- The measure entropy functional is exactly half the proved covariance functional. -/
theorem twice_gaussianObjective (G : NondegenerateGaussianPair) {a b : ℝ}
    (h : a ≠ 0 ∨ b ≠ 0) (β : ℝ) :
    2*gaussianObjective G a b β = G.covariance.balancedObjective a b β := by
  unfold gaussianObjective
  rw [nondegenerate_projection_entropy G h,nondegenerate_joint_entropy,input_max_entropy]
  unfold SumDifference.Covariance.balancedObjective SumDifference.Covariance.objective
  ring

theorem twice_gaussianOptimum (a b β : ℝ) :
    2*gaussianOptimum a b β =
      (2-β)*Real.log (hexagonalForm a b)+(β-1)*Real.log (3/4 : ℝ) := by
  rw [show (3/4 : ℝ) = (4/3 : ℝ)⁻¹ by norm_num,Real.log_inv]
  unfold gaussianOptimum hexagonalForm
  ring

/-- Sharp entropy inequality for every nondegenerate Gaussian law and arbitrary means. -/
theorem gaussianObjective_le (G : NondegenerateGaussianPair) {a b β : ℝ}
    (h : a ≠ 0 ∨ b ≠ 0) (hlo : 4/3 ≤ β) (hhi : β ≤ 2) :
    gaussianObjective G a b β ≤ gaussianOptimum a b β := by
  have hh := G.covariance.balancedObjective_le h hlo hhi
  rw [← twice_gaussianObjective G h,← twice_gaussianOptimum] at hh
  linarith

/-- The complete equality classification, including the endpoints β=4/3 and β=2. -/
theorem gaussianObjective_eq_iff (G : NondegenerateGaussianPair) {a b β : ℝ}
    (h : a ≠ 0 ∨ b ≠ 0) (hlo : 4/3 ≤ β) (hhi : β ≤ 2) :
    gaussianObjective G a b β = gaussianOptimum a b β ↔
      ∃ c : ℝ, 0 < c ∧ G.covariance.x = c ∧ G.covariance.y = c ∧ G.covariance.z = -c/2 := by
  have hh := G.covariance.balancedObjective_eq_iff h hlo hhi
  rw [← twice_gaussianObjective G h,← twice_gaussianOptimum] at hh
  constructor
  · intro he; apply hh.mp; linarith
  · intro he; have hv := hh.mpr he; linarith

/-- The supremum over all nondegenerate Gaussian pairs is attained. -/
theorem gaussianObjective_isGreatest {a b β : ℝ}
    (h : a ≠ 0 ∨ b ≠ 0) (hlo : 4/3 ≤ β) (hhi : β ≤ 2) :
    IsGreatest (Set.range (fun G : NondegenerateGaussianPair => gaussianObjective G a b β))
      (gaussianOptimum a b β) := by
  constructor
  · refine ⟨gaussianPair SumDifference.Covariance.hexagonal (0,0),?_⟩
    apply (gaussianObjective_eq_iff _ h hlo hhi).mpr
    rw [gaussianPair_covariance]
    exact ⟨1,by norm_num,rfl,rfl,by norm_num [SumDifference.Covariance.hexagonal]⟩
  · rintro v ⟨G,rfl⟩
    exact gaussianObjective_le G h hlo hhi

/-- The lower coefficient selected by the hexagonal Gaussian test. -/
def gaussianThreshold (a b : ℝ) : ℝ :=
  2-Real.log (4/3 : ℝ)/Real.log ((4/3 : ℝ)*hexagonalForm a b)

theorem gaussianThreshold_log_pos {a b : ℝ} (hQ : 3 ≤ hexagonalForm a b) :
    0 < Real.log ((4/3 : ℝ)*hexagonalForm a b) := by
  apply Real.log_pos
  nlinarith

theorem gaussianThreshold_mem_interval {a b : ℝ} (hQ : 3 ≤ hexagonalForm a b) :
    4/3 ≤ gaussianThreshold a b ∧ gaussianThreshold a b ≤ 2 := by
  have hQpos : 0 < hexagonalForm a b := by linarith
  have hD := gaussianThreshold_log_pos hQ
  have hL : 0 < Real.log (4/3 : ℝ) := Real.log_pos (by norm_num)
  have hlog : Real.log (4/3 : ℝ) ≤ Real.log (hexagonalForm a b) :=
    Real.log_le_log (by norm_num) (by linarith)
  have he : Real.log ((4/3 : ℝ)*hexagonalForm a b) =
      Real.log (4/3 : ℝ)+Real.log (hexagonalForm a b) :=
    Real.log_mul (by norm_num) hQpos.ne'
  have hquot : Real.log (4/3 : ℝ)/Real.log ((4/3 : ℝ)*hexagonalForm a b) ≤ 2/3 := by
    apply (div_le_iff₀ hD).mpr
    rw [he]
    linarith
  unfold gaussianThreshold
  exact ⟨by linarith,by linarith [div_pos hL hD]⟩

theorem gaussianOptimum_threshold {a b : ℝ} (hQ : 3 ≤ hexagonalForm a b) :
    gaussianOptimum a b (gaussianThreshold a b) = 0 := by
  have hQpos : 0 < hexagonalForm a b := by linarith
  have hD := gaussianThreshold_log_pos hQ
  have he := Real.log_mul (by norm_num : (4/3 : ℝ) ≠ 0) hQpos.ne'
  change Real.log ((4/3 : ℝ)*hexagonalForm a b) = _ at he
  unfold gaussianOptimum gaussianThreshold
  change ((2-(2-Real.log (4/3 : ℝ)/Real.log ((4/3 : ℝ)*hexagonalForm a b)))/2)*
    Real.log (hexagonalForm a b)-((2-Real.log (4/3 : ℝ)/
      Real.log ((4/3 : ℝ)*hexagonalForm a b)-1)/2)*Real.log (4/3 : ℝ) = 0
  rw [he]
  have hn : Real.log (4/3 : ℝ)+Real.log (hexagonalForm a b) ≠ 0 := by rw [← he]; exact hD.ne'
  field_simp [hn]
  <;> ring

/-- In the relevant interval, all Gaussian tests are satisfied exactly at and
above the coefficient of Theorem 1.1. This proves the stated obstruction to
improving that coefficient by varying the Gaussian covariance. -/
theorem gaussian_tests_iff_threshold {a b β : ℝ} (h : a ≠ 0 ∨ b ≠ 0)
    (hQ : 3 ≤ hexagonalForm a b) (hlo : 4/3 ≤ β) (hhi : β ≤ 2) :
    (∀ G : NondegenerateGaussianPair, gaussianObjective G a b β ≤ 0) ↔
      gaussianThreshold a b ≤ β := by
  have hD := gaussianThreshold_log_pos hQ
  have he := Real.log_mul (by norm_num : (4/3 : ℝ) ≠ 0)
    (show hexagonalForm a b ≠ 0 by linarith)
  have hgreatest := gaussianObjective_isGreatest h hlo hhi
  have hopt : (∀ G : NondegenerateGaussianPair, gaussianObjective G a b β ≤ 0) ↔
      gaussianOptimum a b β ≤ 0 := by
    constructor
    · intro hh
      obtain ⟨G,hG⟩ := hgreatest.1
      rw [← hG]
      exact hh G
    · intro hh G
      exact (gaussianObjective_le G h hlo hhi).trans hh
  rw [hopt]
  have hid : 2*gaussianOptimum a b β =
      (2-β)*Real.log ((4/3 : ℝ)*hexagonalForm a b)-Real.log (4/3 : ℝ) := by
    rw [he]
    unfold gaussianOptimum hexagonalForm
    ring
  unfold gaussianThreshold
  have hf : gaussianOptimum a b β ≤ 0 ↔
      (2-β)*Real.log ((4/3 : ℝ)*hexagonalForm a b) ≤ Real.log (4/3 : ℝ) := by
    constructor <;> intro hh <;> linarith
  rw [hf,← le_div_iff₀ hD]
  constructor <;> intro hh <;> linarith

end SumDifference.GaussianEntropy
