/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GaussianTranslatedCutoffs

/-! The analytic passage of a homogeneous entropy inequality from smooth
compact probability densities to Gaussian laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ContDiff
namespace SumDifference.GaussianEntropy

/-- The domain of smooth compactly supported probability densities. -/
def hasSmoothCompactProbabilityDensity (μ : Measure (ℝ×ℝ)) : Prop :=
  ∃ f : ℝ×ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ z, 0 ≤ f z) ∧
    (∫ z, f z ∂volume.prod volume) = 1 ∧
    μ = (volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))

/-- Rows here have the conventional coefficient order (coefficient of V, coefficient of W). -/
def rowProjection (u : ℝ×ℝ) := rowMap u.2 u.1

def projectedEntropy (μ : Measure (ℝ×ℝ)) (u : ℝ×ℝ) : ℝ :=
  measureEntropy (μ.map (rowProjection u)) volume

def maxProjectedEntropy (μ : Measure (ℝ×ℝ)) (R : Finset (ℝ×ℝ)) (hR : R.Nonempty) : ℝ :=
  R.sup' hR (projectedEntropy μ)

def balancedEntropy (μ : Measure (ℝ×ℝ)) (R : Finset (ℝ×ℝ)) (hR : R.Nonempty)
    (u : ℝ×ℝ) (β : ℝ) : ℝ :=
  (2-β)*projectedEntropy μ u+(β-1)*measureEntropy μ (volume.prod volume)-
    β*maxProjectedEntropy μ R hR

/-- The Gaussian passage for the homogeneous inequality of
the companion paper *Lower bounds for sum–difference exponents*.
The hypothesis is the inequality on smooth compactly supported densities; it
is supplied by homogenization and the lattice limit. -/
theorem compact_entropy_inequality_extends_to_gaussian (R : Finset (ℝ×ℝ)) (hR : R.Nonempty)
    (hRows : ∀ u ∈ R, u.1 ≠ 0 ∨ u.2 ≠ 0) (u : ℝ×ℝ) (hu : u.1 ≠ 0 ∨ u.2 ≠ 0) (β : ℝ)
    (hcompact : ∀ μ : Measure (ℝ×ℝ), hasSmoothCompactProbabilityDensity μ →
      balancedEntropy μ R hR u β ≤ 0) (G : NondegenerateGaussianPair) :
    balancedEntropy G.law R hR u β ≤ 0 := by
  obtain ⟨ρ,hρ,hjoint,hproj⟩ := nondegenerate_smooth_compact_entropy_approximation G
  have hmax : Tendsto (fun n => maxProjectedEntropy (ρ n) R hR) atTop
      (𝓝 (maxProjectedEntropy G.law R hR)) :=
    Filter.Tendsto.finset_sup'_nhds_apply hR (fun v hv => (hproj v.2 v.1 (hRows v hv).symm).2)
  have hout : Tendsto (fun n => projectedEntropy (ρ n) u) atTop (𝓝 (projectedEntropy G.law u)) :=
    (hproj u.2 u.1 hu.symm).2
  have hlim : Tendsto (fun n => balancedEntropy (ρ n) R hR u β) atTop
      (𝓝 (balancedEntropy G.law R hR u β)) :=
    ((hout.const_mul (2-β)).add (hjoint.const_mul (β-1))).sub (hmax.const_mul β)
  exact le_of_tendsto hlim (Eventually.of_forall (fun n => hcompact (ρ n) (hρ n).2.2))

end SumDifference.GaussianEntropy
