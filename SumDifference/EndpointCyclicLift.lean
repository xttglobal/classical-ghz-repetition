/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.LatticePrimitive
import Foundations.Entropy.FiniteInequalities

/-! Entropy of bounded carry mixtures in primitive projections of a lattice
sample of a continuous compactly supported density. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators Classical ENNReal
open Foundations.Entropy

namespace SumDifference.EndpointCyclicLift
open LatticeMesh GaussianEntropy

/-- A fixed finite carry, independent of an integer-valued variable. -/
def addCarry (r p : FiniteLaw ℤ) : FiniteLaw ℤ :=
  FiniteLaw.mixture r.support r.mass (fun i _ => r.mass_nonneg i) r.sum_mass
    (fun i => FiniteLaw.map (Equiv.addRight i) p)

theorem addCarry_mass (r p : FiniteLaw ℤ) (k : ℤ) :
    (addCarry r p).mass k = ∑ i ∈ r.support, r.mass i * p.mass (k-i) := by
  unfold addCarry
  rw [FiniteLaw.mass_mixture]
  apply Finset.sum_congr rfl
  intro i _
  rw [finiteLaw_equiv_mass]
  rfl

def histogram (p : FiniteLaw ℤ) (n : ℕ) (t : ℝ) : ℝ :=
  ((n:ℝ)+1) * p.mass (scalarIndex n t)

theorem histogram_entropy (p : FiniteLaw ℤ) (n : ℕ) :
    entropy p - Real.log ((n:ℝ)+1) = densityEntropy (histogram p n) volume := by
  let N := (n:ℝ)+1
  have hN : 0 < N := by dsimp [N]; positivity
  let step (k : ℤ) := (scalarCell n k).indicator (fun _ => Real.negMulLog (N*p.mass k))
  have ident (t : ℝ) : Real.negMulLog (histogram p n t) = ∑ k ∈ p.support, step k t := by
    by_cases ht : scalarIndex n t ∈ p.support
    · rw [Finset.sum_eq_single_of_mem (scalarIndex n t) ht (fun k _ hk => ?_)]
      · simp only [step, indicator_of_mem (show t ∈ scalarCell n (scalarIndex n t) from rfl)]
        rfl
      · exact indicator_of_notMem (show t ∉ scalarCell n k from fun h => hk (Eq.symm h)) _
    · rw [Finset.sum_eq_zero (fun k hk => ?_)]
      · simp [histogram,(p.mass_eq_zero _).mpr ht, Real.negMulLog_zero]
      · exact indicator_of_notMem (show t ∉ scalarCell n k from fun h => ht (h.symm ▸ hk)) _
  have integr (k : ℤ) : Integrable (step k) volume :=
    (integrableOn_const (C := Real.negMulLog (N*p.mass k))
      (by rw [scalarCell_volume]; exact ENNReal.ofReal_ne_top)).integrable_indicator (scalarCell_measurable n k)
  have one (k : ℤ) : ∫ t, step k t ∂volume =
      Real.negMulLog (p.mass k) - p.mass k * Real.log N := by
    simp only [step, integral_indicator (scalarCell_measurable n k), setIntegral_const,
      Measure.real, scalarCell_volume, ENNReal.toReal_ofReal (by positivity : 0 ≤ ((n:ℝ)+1)⁻¹),
      smul_eq_mul, Real.negMulLog_mul]
    change N⁻¹ * (p.mass k * Real.negMulLog N + N * Real.negMulLog (p.mass k)) = _
    rw [Real.negMulLog, mul_comm N]
    field_simp
    ring
  unfold densityEntropy
  simp_rw [ident]
  rw [integral_finsetSum _ (fun k _ => integr k)]
  simp_rw [one]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_mass, one_mul]
  rfl

private theorem index_shift (n : ℕ) (t : ℝ) (c : ℤ) :
    scalarIndex n (t - (c:ℝ)/((n:ℝ)+1)) = scalarIndex n t - c := by
  unfold scalarIndex
  rw [mul_sub, show ((n:ℝ)+1) * ((c:ℝ)/((n:ℝ)+1)) = c by field_simp, Int.floor_sub_intCast]

private theorem scalar_shift (n : ℕ) (t : ℝ) (c : ℤ) :
    meshScalar n (t - (c:ℝ)/((n:ℝ)+1)) = meshScalar n t - (c:ℝ)/((n:ℝ)+1) := by
  change (scalarIndex n (t - (c:ℝ)/((n:ℝ)+1)) : ℝ)/((n:ℝ)+1) =
    (scalarIndex n t : ℝ)/((n:ℝ)+1) - (c:ℝ)/((n:ℝ)+1)
  rw [index_shift, Int.cast_sub, sub_div]

private theorem grid_shift_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hmass : ∫ z, f z ∂volume.prod volume = 1) (t : ℝ) (c : ℤ) :
    Tendsto (fun n : ℕ => gridMarginal f n (t - (c:ℝ)/((n:ℝ)+1))) atTop
      (𝓝 (compactMarginal f t)) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp (tendsto_add_atTop_nat 1)
  have hshift : Tendsto (fun n : ℕ => (c:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
         (tendsto_const_nhds (x := (c:ℝ))).mul (tendsto_inv_atTop_zero.comp hN)
  obtain ⟨R,C,hR,hC,hfbound,hbound⟩ := compact_grid_common_bound f hf hc
  have raw : Tendsto (fun n : ℕ => rawGridMarginal f n (t - (c:ℝ)/((n:ℝ)+1))) atTop
      (𝓝 (compactMarginal f t)) := by
    apply tendsto_integral_of_dominated_convergence ((scalarBall R).indicator (fun _ => C))
    · intro n
      exact ((hf.measurable.comp (meshPoint_measurable n)).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact (integrableOn_const (C := C) (isCompact_closedBall (0:ℝ) R).measure_ne_top).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    · intro n
      exact Eventually.of_forall fun q => (hbound n (_,q)).trans (prod_ball_indicator_snd R C hC _ q)
    · apply Eventually.of_forall
      intro q
      apply hf.continuousAt.tendsto.comp
      apply Filter.Tendsto.prodMk_nhds _ (meshScalar_tendsto q)
      simp only [scalar_shift]
      simpa only [sub_zero] using (meshScalar_tendsto t).sub hshift
  simpa only [gridMarginal, Pi.div_def, div_one] using raw.div (meshMass_tendsto f hf hc hmass)
    (by norm_num : (1:ℝ) ≠ 0)

private theorem grid_bound (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hp : ∀ z, 0 ≤ f z) (hmass : ∫ z, f z ∂volume.prod volume = 1) :
    ∃ R C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ gridMarginal f n t ∧
      gridMarginal f n t ≤ (scalarBall R).indicator (fun _ => C) t := by
  obtain ⟨R,C,hR,hC,hfbound,hbound⟩ := compact_grid_common_bound f hf hc
  let D := volume.real (scalarBall R) * C
  have hD : 0 ≤ D := mul_nonneg ENNReal.toReal_nonneg hC
  refine ⟨R,2*D,by positivity,?_⟩
  filter_upwards [(meshMass_tendsto f hf hc hmass).eventually
    (eventually_gt_nhds (by norm_num : (1/2:ℝ)<1))] with n hn
  intro t
  have hn₀ : 0 < meshMass f n := by linarith
  have hraw : 0 ≤ rawGridMarginal f n t := integral_nonneg fun _ => hp _
  refine ⟨div_nonneg hraw hn₀.le, ?_⟩
  have hb := bounded_fiber_integral_bound (meshSample f n)
    (hf.measurable.comp (meshPoint_measurable n)) R C hC (hbound n) t
  change ‖rawGridMarginal f n t‖ ≤ _ at hb
  rw [Real.norm_of_nonneg hraw] at hb
  apply (div_le_iff₀ hn₀).mpr
  by_cases ht : t ∈ scalarBall R
  · rw [indicator_of_mem ht] at hb ⊢
    change rawGridMarginal f n t ≤ D at hb
    change rawGridMarginal f n t ≤ 2*D*meshMass f n
    nlinarith
  · rw [indicator_of_notMem ht] at hb ⊢
    simpa only [zero_mul] using hb

private def shiftedDensity (f : ℝ×ℝ → ℝ) (r : FiniteLaw ℤ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ c ∈ r.support, r.mass c * gridMarginal f n (t - (c:ℝ)/((n:ℝ)+1))

private theorem shiftedDensity_entropy_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z) (hmass : ∫ z, f z ∂volume.prod volume = 1)
    (r : FiniteLaw ℤ) :
    Tendsto (fun n => densityEntropy (shiftedDensity f r n) volume) atTop
      (𝓝 (densityEntropy (compactMarginal f) volume)) := by
  obtain ⟨R,C,hC,hbound⟩ := grid_bound f hf hc hp hmass
  let B := ∑ c ∈ r.support, |(c:ℝ)|
  apply boundedSupport_entropy_tendsto volume (scalarBall (R+B)) Metric.isClosed_closedBall.measurableSet
    (isCompact_closedBall (0:ℝ) (R+B)).measure_ne_top C hC _ _
  · intro n
    unfold shiftedDensity
    apply Finset.measurable_fun_sum
    intro c _
    exact measurable_const.mul ((gridMarginal_measurable f hf n).comp (measurable_id.sub measurable_const))
  · filter_upwards [hbound] with n hn
    intro t
    refine ⟨Finset.sum_nonneg (fun c _ => mul_nonneg (r.mass_nonneg c) (hn _).1), ?_⟩
    have hpoint (c : ℤ) (hc' : c ∈ r.support) :
        gridMarginal f n (t-(c:ℝ)/((n:ℝ)+1)) ≤ (scalarBall (R+B)).indicator (fun _ => C) t := by
      refine (hn _).2.trans ?_
      by_cases hx : t-(c:ℝ)/((n:ℝ)+1) ∈ scalarBall R
      · have hb : |(c:ℝ)| ≤ B := Finset.single_le_sum (f := fun d : ℤ => |(d:ℝ)|)
          (fun d _ => abs_nonneg (d:ℝ)) hc'
        have hd : |(c:ℝ)/((n:ℝ)+1)| ≤ |(c:ℝ)| := by
          rw [abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
          apply div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have ht : t ∈ scalarBall (R+B) := by
          rw [scalarBall, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx ⊢
          have := abs_add_le (t-(c:ℝ)/((n:ℝ)+1)) ((c:ℝ)/((n:ℝ)+1))
          rw [sub_add_cancel] at this
          linarith
        rw [indicator_of_mem hx, indicator_of_mem ht]
      · rw [indicator_of_notMem hx]
        exact indicator_nonneg (fun _ _ => hC) _
    calc
      _ ≤ ∑ c ∈ r.support, r.mass c * (scalarBall (R+B)).indicator (fun _ => C) t :=
        Finset.sum_le_sum fun c hc' => mul_le_mul_of_nonneg_left (hpoint c hc') (r.mass_nonneg c)
      _ = _ := by rw [← Finset.sum_mul, r.sum_mass, one_mul]
  · apply Eventually.of_forall
    intro t
    have h := tendsto_finsetSum r.support (fun c _ =>
      (tendsto_const_nhds (x := r.mass c)).mul (grid_shift_tendsto f hf hc hmass t c))
    simpa only [shiftedDensity, ← Finset.sum_mul, r.sum_mass, one_mul] using h

private theorem shifted_histogram (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hp : ∀ z, 0 ≤ f z) (r : FiniteLaw ℤ) (n : ℕ) (hn : meshMass f n ≠ 0) :
    histogram (addCarry r (FiniteLaw.fst (latticeLawTotal f hf hc hp n))) n = shiftedDensity f r n := by
  funext t
  unfold histogram shiftedDensity
  rw [latticeLawTotal, dif_pos hn, addCarry_mass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [latticeLaw_fst_mass, gridMarginal_on_scalarCell f n (scalarIndex n t-c)
    (show t-(c:ℝ)/((n:ℝ)+1) ∈ scalarCell n (scalarIndex n t-c) from index_shift n t c)]
  field_simp

theorem fst_carry_entropy_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hp : ∀ z, 0 ≤ f z) (hmass : ∫ z, f z ∂volume.prod volume = 1) (r : FiniteLaw ℤ) :
    Tendsto (fun n => entropy (addCarry r (FiniteLaw.fst (latticeLawTotal f hf hc hp n))) -
      Real.log ((n:ℝ)+1)) atTop (𝓝 (densityEntropy (compactMarginal f) volume)) := by
  apply (shiftedDensity_entropy_tendsto f hf hc hp hmass r).congr'
  filter_upwards [(meshMass_tendsto f hf hc hmass).eventually
    (eventually_gt_nhds (by norm_num : (0:ℝ)<1))] with n hn
  rw [histogram_entropy, shifted_histogram f hf hc hp r n hn.ne']

/-- The same compact primitive projection entropy limit holds after convolving
with any fixed finitely supported law of integer carries. -/
theorem primitive_carry_entropy_tendsto (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hp : ∀ z, 0 ≤ f z) (hmass : ∫ z, f z ∂volume.prod volume = 1)
    (a b : ℤ) (hprim : Int.gcd a b = 1) (r : FiniteLaw ℤ) :
    Tendsto (fun n => entropy (addCarry r (FiniteLaw.map (latticeIntegerRow a b)
      (latticeLawTotal f hf hc hp n))) - Real.log ((n:ℝ)+1)) atTop
      (𝓝 (measureEntropy (((volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))).map
        (latticeRealRow a b)) volume)) := by
  obtain ⟨c,d,hd⟩ := LatticeArithmetic.primitive_completion a b hprim
  let g := transportedDensity f a b c d hd
  have hg : Continuous g := transportedDensity_continuous f hf a b c d hd
  have hgc : HasCompactSupport g := transportedDensity_compact f hc a b c d hd
  have hgp : ∀ z, 0 ≤ g z := transportedDensity_nonneg f hp a b c d hd
  have hgm : ∫ z, g z ∂volume.prod volume = 1 :=
    (transportedDensity_mass f a b c d hd).trans hmass
  have hID : densityEntropy (compactMarginal g) volume =
      measureEntropy (((volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))).map
        (latticeRealRow a b)) volume := by
    rw [← transportedDensity_projection_law f a b c d hd, compactMarginal_projection_law g hg hgc hgp,
      measureEntropy_withDensity volume (compactMarginal g) (compactMarginal_measurable g hg)
        (fun t => integral_nonneg fun _ => hgp _)]
  rw [← hID]
  apply (fst_carry_entropy_tendsto g hg hgc hgp hgm r).congr'
  filter_upwards [(meshMass_tendsto f hf hc hmass).eventually
    (eventually_gt_nhds (by norm_num : (0:ℝ)<1))] with n hn
  have hgn : meshMass g n ≠ 0 := by
    rw [transportedDensity_meshMass f hf hc a b c d hd]
    exact hn.ne'
  have hl : FiniteLaw.fst (latticeLawTotal g hg hgc hgp n) =
      FiniteLaw.map (latticeIntegerRow a b) (latticeLawTotal f hf hc hp n) := by
    simp only [latticeLawTotal,dif_pos hgn,dif_pos hn.ne']
    rw [transportedDensity_latticeLaw f hf hc hp a b c d hd n hn.ne', FiniteLaw.fst, FiniteLaw.map_comp]
    rfl
  rw [hl]

theorem primitive_carry_entropy_gap (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hp : ∀ z, 0 ≤ f z) (hmass : ∫ z, f z ∂volume.prod volume = 1)
    (a b : ℤ) (hprim : Int.gcd a b = 1) (r : FiniteLaw ℤ) :
    Tendsto (fun n => let p := FiniteLaw.map (latticeIntegerRow a b) (latticeLawTotal f hf hc hp n)
      entropy (addCarry r p) - entropy p) atTop (𝓝 0) := by
  simpa only [sub_sub_sub_cancel_right, sub_self] using
    (primitive_carry_entropy_tendsto f hf hc hp hmass a b hprim r).sub
      (lattice_primitive_entropy_tendsto f hf hc hp hmass a b hprim)

end SumDifference.EndpointCyclicLift
