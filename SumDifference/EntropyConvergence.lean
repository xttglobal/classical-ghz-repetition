/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GaussianMeasureEntropy

/-! Entropy convergence under a fixed positive integrable envelope whose
entropy is integrable. In particular this supplies the Gaussian envelope
argument. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SumDifference.GaussianEntropy

/-- Continuity at zero supplies a uniform bound for the relative density term. -/
theorem relative_entropy_bound (C : ℝ) :
    ∃ K : ℝ, ∀ t ∈ Set.Icc 0 C, ‖Real.negMulLog t‖ ≤ K := by
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image Real.continuous_negMulLog.norm.continuousOn
  exact ⟨K,fun t ht => hK (Set.mem_image_of_mem _ ht)⟩

/-- A dominating density controls the absolute entropy integrand, including
points where the tested density vanishes. -/
theorem negMulLog_domination {u g C K : ℝ} (hg : 0 < g) (hu : 0 ≤ u)
    (hC : u ≤ C*g) (hK : ∀ t ∈ Set.Icc 0 C, ‖Real.negMulLog t‖ ≤ K) :
    ‖Real.negMulLog u‖ ≤ C*‖Real.negMulLog g‖+K*g := by
  let t := u/g
  have ht : 0 ≤ t := div_nonneg hu hg.le
  have htC : t ≤ C := (div_le_iff₀ hg).mpr hC
  have hu_eq : u = g*t := by dsimp [t]; field_simp
  rw [hu_eq,Real.negMulLog_mul]
  calc
    ‖t*Real.negMulLog g+g*Real.negMulLog t‖ ≤
        ‖t*Real.negMulLog g‖+‖g*Real.negMulLog t‖ := norm_add_le _ _
    _ = t*‖Real.negMulLog g‖+g*‖Real.negMulLog t‖ := by
      rw [norm_mul,norm_mul,Real.norm_of_nonneg ht,Real.norm_of_nonneg hg.le]
    _ ≤ C*‖Real.negMulLog g‖+g*K :=
      add_le_add (mul_le_mul_of_nonneg_right htC (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hK t ⟨ht,htC⟩) hg.le)
    _ = C*‖Real.negMulLog g‖+K*g := by ring

/-- Dominated convergence for the entropy integral. Density domination is only
required eventually, allowing normalization of expanding cutoffs. -/
theorem densityEntropy_tendsto_of_domination {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (g : α → ℝ) (F : ℕ → α → ℝ) (C : ℝ)
    (hg : ∀ x, 0 < g x) (hgi : Integrable g ν)
    (hge : Integrable (fun x => Real.negMulLog (g x)) ν)
    (hm : ∀ n, Measurable (F n))
    (hb : ∀ᶠ n in atTop, ∀ x, 0 ≤ F n x ∧ F n x ≤ C*g x)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => densityEntropy (F n) ν) atTop (𝓝 (densityEntropy g ν)) := by
  obtain ⟨K,hK⟩ := relative_entropy_bound C
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => C*‖Real.negMulLog (g x)‖+K*g x)
  · exact Eventually.of_forall (fun n =>
      (Real.continuous_negMulLog.measurable.comp (hm n)).aestronglyMeasurable)
  · exact hb.mono (fun n hn => Eventually.of_forall
      (fun x => negMulLog_domination (hg x) (hn x).1 (hn x).2 hK))
  · exact (hge.norm.const_mul C).add (hgi.const_mul K)
  · filter_upwards [hl] with x hx
    exact Real.continuous_negMulLog.continuousAt.tendsto.comp hx

/-- Mass retained by an expanding cutoff. -/
def cutoffMass {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (g : α → ℝ) (χ : ℕ → α → ℝ) (n : ℕ) : ℝ := ∫ x, χ n x*g x ∂ν

def normalizedCutoff {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (g : α → ℝ) (χ : ℕ → α → ℝ) (n : ℕ) (x : α) : ℝ :=
  χ n x*g x/cutoffMass ν g χ n

theorem cutoffMass_tendsto {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (g : α → ℝ) (χ : ℕ → α → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hgm : Measurable g) (hgi : Integrable g ν)
    (hgmass : ∫ x, g x ∂ν = 1) (hm : ∀ n, Measurable (χ n))
    (hb : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => χ n x) atTop (𝓝 1)) :
    Tendsto (cutoffMass ν g χ) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => ∫ x, χ n x*g x ∂ν) atTop (𝓝 (∫ x, g x ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence g
    · exact fun n => ((hm n).mul hgm).aestronglyMeasurable
    · exact hgi
    · intro n
      exact Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hb n x).1 (hg x))]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb n x).2 (hg x))
    · filter_upwards [hl] with x hx
      simpa only [one_mul] using hx.mul (tendsto_const_nhds (x := g x))
  rw [hgmass] at ht
  convert ht using 1
  funext n
  rfl

/-- Expanding, normalized cutoffs of an entropy-integrable density converge in
entropy. The cutoff itself need not preserve mass; its normalizer is proved
to converge to one, and supplies the eventual twice-density envelope. -/
theorem normalizedCutoff_entropy_tendsto {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (g : α → ℝ) (χ : ℕ → α → ℝ)
    (hg : ∀ x, 0 < g x) (hgm : Measurable g) (hgi : Integrable g ν)
    (hge : Integrable (fun x => Real.negMulLog (g x)) ν)
    (hgmass : ∫ x, g x ∂ν = 1) (hm : ∀ n, Measurable (χ n))
    (hb : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => χ n x) atTop (𝓝 1)) :
    Tendsto (fun n => densityEntropy (normalizedCutoff ν g χ n) ν) atTop
      (𝓝 (densityEntropy g ν)) := by
  have hZ := cutoffMass_tendsto ν g χ (fun x => (hg x).le) hgm hgi hgmass hm hb hl
  have hZe : ∀ᶠ n in atTop, (1/2 : ℝ) < cutoffMass ν g χ n :=
    hZ.eventually (eventually_gt_nhds (by norm_num : (1/2 : ℝ) < 1))
  apply densityEntropy_tendsto_of_domination ν g (normalizedCutoff ν g χ) 2 hg hgi hge
  · intro n
    exact ((hm n).mul hgm).div_const _
  · refine hZe.mono (fun n hn x => ?_)
    have hn0 : 0 < cutoffMass ν g χ n := by linarith
    constructor
    · exact div_nonneg (mul_nonneg (hb n x).1 (hg x).le) hn0.le
    · change χ n x*g x/cutoffMass ν g χ n ≤ 2*g x
      apply (div_le_iff₀ hn0).mpr
      have hh := mul_le_mul_of_nonneg_right (hb n x).2 (hg x).le
      nlinarith [hg x]
  · filter_upwards [hl] with x hx
    have hh := (hx.mul (tendsto_const_nhds (x := g x))).div hZ (by norm_num : (1 : ℝ) ≠ 0)
    simpa only [one_mul,div_one,normalizedCutoff,Pi.div_def] using hh

theorem normalizedCutoff_mass {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (g : α → ℝ) (χ : ℕ → α → ℝ) (n : ℕ)
    (hZ : cutoffMass ν g χ n ≠ 0) :
    ∫ x, normalizedCutoff ν g χ n x ∂ν = 1 := by
  unfold normalizedCutoff
  rw [integral_div]
  exact div_self hZ

end SumDifference.GaussianEntropy
