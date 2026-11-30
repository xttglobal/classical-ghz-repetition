/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GaussianMeasureEntropy

/-! Intrinsic Radon–Nikodym entropy and its integrability are invariant under
measure-preserving measurable equivalences. This includes translations. -/
noncomputable section
open MeasureTheory
namespace SumDifference.GaussianEntropy

theorem measureEntropy_map_equiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] (e : α ≃ᵐ α)
    (he : MeasurePreserving e ν ν) : measureEntropy (μ.map e) ν = measureEntropy μ ν := by
  have hh := e.measurableEmbedding.rnDeriv_map μ ν
  rw [he.map_eq] at hh
  unfold measureEntropy densityEntropy
  calc
    (∫ x, Real.negMulLog (((μ.map e).rnDeriv ν x).toReal) ∂ν) =
        ∫ x, Real.negMulLog (((μ.map e).rnDeriv ν (e x)).toReal) ∂ν :=
      (he.integral_comp' _).symm
    _ = ∫ x, Real.negMulLog ((μ.rnDeriv ν x).toReal) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hh] with x hx
      rw [hx]

theorem entropyIntegrable_map_equiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] (e : α ≃ᵐ α)
    (he : MeasurePreserving e ν ν) (hi : entropyIntegrable μ ν) :
    entropyIntegrable (μ.map e) ν := by
  have hh := e.measurableEmbedding.rnDeriv_map μ ν
  rw [he.map_eq] at hh
  apply (he.integrable_comp_emb e.measurableEmbedding).mp
  apply hi.congr
  filter_upwards [hh] with x hx
  change Real.negMulLog ((μ.rnDeriv ν x).toReal) =
    Real.negMulLog (((μ.map e).rnDeriv ν (e x)).toReal)
  rw [hx]

end SumDifference.GaussianEntropy
