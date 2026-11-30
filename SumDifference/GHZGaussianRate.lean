/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GHZTypeCoding
import SumDifference.EndpointCyclicTransfer

/-! The unconditional classical GHZ repetition lower bound. Exact uniform
parity padding and the compact lattice carry theorem of `EndpointCyclicLift` remove the
need for a second Riemann-sum argument on separate parity cosets. -/
noncomputable section
open MeasureTheory Filter Foundations.Entropy Foundations.Entropy.FiniteLaw
open scoped Topology Classical BigOperators
namespace SumDifference.GHZGaussianRate
open GHZLinearHash GHZTypeCoding GHZRate LatticeMesh GaussianEntropy
open EndpointResidueEncoding EndpointCyclicLift

private theorem bit_cast (x : ℤ) : bit x=(x : ZMod 2) := by
  calc
    bit x = (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (x : ZMod 4) := by
      rw [ZMod.castHom_apply,ZMod.cast_eq_val]; rfl
    _ = _ := map_intCast _ _

private theorem lift_parity (U : FiniteLaw (ℤ×ℤ)) (R : FiniteLaw (ZMod 2×ZMod 2)) (a b : ℤ) :
    map (bit ∘ latticeIntegerRow a b) (liftLaw 2 U R)=map (residueRow a b) R := by
  rw [liftLaw,map_comp]
  have obs : (bit ∘ latticeIntegerRow a b) ∘ encodePair 2=residueRow a b ∘ Prod.snd := by
    funext z
    simp only [Function.comp_apply,row_encode,bit_cast]
    have red (m : ℕ) [NeZero m] (k : ℤ) (r : ZMod m) : ((encode m (k,r) : ℤ) : ZMod m)=r := by simp [encode]
    exact red _ _ _
  rw [obs,←map_comp]
  exact congrArg _ (snd_prod U R)

private theorem conditional_limit (R : FiniteLaw (ZMod 2×ZMod 2))
    (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hp : ∀ z, 0≤f z)
    (hm : ∫ z, f z ∂volume.prod volume = 1) (a b : ℤ) (hab : a.gcd b=1) :
    let P := fun n => liftLaw 2 (latticeLawTotal f hf hc hp n) R
    Tendsto (fun n => entropy (map (latticeIntegerRow a b) (P n))-
      entropy (map (bit ∘ latticeIntegerRow a b) (P n))-Real.log ((n:ℝ)+1)) atTop
      (𝓝 (measureEntropy (((volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))).map
        (rowMap (b:ℝ) (a:ℝ))) volume)) := by
  dsimp only
  let Q := map (residueRow a b) R
  have one : ∑ j ∈ Q.support.attach, Q.mass j=1 := by rw [Finset.sum_attach]; exact Q.sum_mass
  have hr : latticeRealRow a b=⇑(rowMap (b:ℝ) (a:ℝ)) := by funext z; simp [latticeRealRow,rowMap_apply]
  have lim := tendsto_finsetSum Q.support.attach (fun j _ =>
    (primitive_carry_entropy_tendsto f hf hc hp hm a b hab (conditionalCarry 2 R a b j)).const_mul (Q.mass j))
  simp only [← Finset.sum_mul,one,one_mul,hr] at lim
  apply lim.congr'
  filter_upwards [] with n
  rw [lift_parity,lift_row_entropy,add_sub_cancel_left]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,one,one_mul,Q]

private def coeff : Fin 3 → ℤ×ℤ := ![(1,0),(0,1),(1,1)]
private def hrow (μ : Measure (ℝ×ℝ)) (i : Fin 3) :=
  measureEntropy (μ.map (rowMap ((coeff i).2:ℝ) ((coeff i).1:ℝ))) volume
private theorem row_eq (i : Fin 3) : rows i=latticeIntegerRow (coeff i).1 (coeff i).2 := by
  fin_cases i <;> funext z <;> simp [rows,coeff,latticeIntegerRow]
private theorem primitive (i : Fin 3) : Int.gcd (coeff i).1 (coeff i).2=1 := by
  fin_cases i <;> decide

private abbrev maxH (H : Fin 3 → ℝ) := Finset.univ.sup' Finset.univ_nonempty H
private def score (μ : Measure (ℝ×ℝ)) :=
  2*Real.log 2+measureEntropy μ (volume.prod volume)-2*maxH (hrow μ)

private theorem compact_bound (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hp : ∀ z, 0≤f z) (hm : ∫ z,f z ∂volume.prod volume=1) :
    score ((volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))) ≤ logGrowth := by
  let R : FiniteLaw (ZMod 2×ZMod 2) := uniform Finset.univ Finset.univ_nonempty
  have entR : entropy R=2*Real.log 2 := by
    rw [entropy_uniform]
    simp only [Finset.card_univ,Fintype.card_prod,ZMod.card]
    norm_num only [Nat.cast_mul,Nat.cast_ofNat]
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  let P := fun n => liftLaw 2 (latticeLawTotal f hf hc hp n) R
  let μ := (volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))
  have hl (i : Fin 3) : Tendsto (fun n => conditionalRow (P n) i-Real.log ((n:ℝ)+1))
      atTop (𝓝 (hrow μ i)) := by
    simpa only [conditionalRow,row_eq,P,μ,hrow] using conditional_limit R f hf hc hp hm _ _ (primitive i)
  have mx := Filter.Tendsto.finset_sup'_nhds_apply (s := (Finset.univ : Finset (Fin 3)))
    Finset.univ_nonempty (fun i _ => hl i)
  have hj := lattice_joint_entropy_tendsto f hf hc hp hm
  rw [←measureEntropy_withDensity _ _ hf.measurable hp] at hj
  apply le_of_tendsto ((hj.const_add (2*Real.log 2)).sub (mx.const_mul 2))
  filter_upwards [] with n
  have h := entropy_bound (P n)
  dsimp only [P] at h
  rw [lift_entropy,entR] at h
  simp only [finset_sup'_sub_const]
  dsimp only [P]
  linarith only [h]

private theorem gaussian_bound (G : NondegenerateGaussianPair) : score G.law ≤ logGrowth := by
  obtain ⟨μ,hμ,hj,hr⟩ := nondegenerate_smooth_compact_entropy_approximation G
  have rowslim (i : Fin 3) : Tendsto (fun n => hrow (μ n) i) atTop (𝓝 (hrow G.law i)) := by
    apply (hr _ _ ?_).2
    fin_cases i <;> norm_num [coeff]
  have mx := Filter.Tendsto.finset_sup'_nhds_apply (s := (Finset.univ : Finset (Fin 3)))
    Finset.univ_nonempty (fun i _ => rowslim i)
  apply le_of_tendsto ((hj.const_add (2*Real.log 2)).sub (mx.const_mul 2))
  filter_upwards [] with n
  obtain ⟨f,hf,hc,hp,hm,he⟩ := (hμ n).2.2
  change score (μ n)≤_
  rw [he]
  exact compact_bound f hf.continuous hc hp hm

/-- The logarithmic growth in numbers of wins is at least log(2 sqrt(3)). -/
theorem log_lower : Real.log (2*Real.sqrt 3) ≤ logGrowth := by
  let S : Covariance := ⟨1,1,-1/2,by norm_num,by norm_num⟩
  let G := gaussianPair S 0
  have cv : G.covariance=S := gaussianPair_covariance S 0
  have rowval (i : Fin 3) : hrow G.law i=(1/2:ℝ)*Real.log (2*Real.pi*Real.exp 1) := by
    unfold hrow
    rw [nondegenerate_projection_entropy G (by fin_cases i <;> norm_num [coeff]),cv]
    fin_cases i <;> norm_num [coeff,S,Covariance.variance]
  have h := gaussian_bound G
  unfold score maxH at h
  rw [Finset.sup'_eq_of_forall _ (hrow G.law) (fun i _ => rowval i),nondegenerate_joint_entropy,cv] at h
  norm_num [S,Covariance.det] at h
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt (by norm_num)]
  have ld : Real.log (3/4:ℝ)=Real.log 3-2*Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  linarith

/-- Unconditional lower bound on the limiting classical GHZ win probability per coordinate. -/
theorem sqrt_three_div_two_le_rho : Real.sqrt 3/2 ≤ rho := by
  have h := Real.exp_le_exp.mpr log_lower
  rw [Real.exp_log (by positivity)] at h
  unfold rho
  linarith

/-- Sharpness of the classical sum–difference exponent determines the GHZ rate. -/
theorem rho_eq_of_classical_sharp
    (valid : ValidSlopeSystem RationalGL2.standardInputs ((-1:ℚ):Slope))
    (sharp : SD RationalGL2.standardInputs ((-1:ℚ):Slope) valid=Endpoint.beta) :
    rho=Real.sqrt 3/2 := by
  apply le_antisymm _ sqrt_three_div_two_le_rho
  have sqr : (2*Real.sqrt 3)^2=(12:ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have log12 : Real.log 12=2*Real.log (2*Real.sqrt 3) := by rw [←sqr,Real.log_pow]; norm_num
  have upper : logGrowth ≤ Real.log (2*Real.sqrt 3) := by
    apply le_of_tendsto growth_limit
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨t,ht⟩ := attained n
    have count : (W n)^2≤12^n := by
      by_contra! h
      rw [←ht] at h
      exact (EndpointGHZ.violation_of_squared_count t valid h).ne' sharp
    have h := Real.log_le_log (by positivity [W_pos n] : 0 < (W n:ℝ)^2)
      (show (W n:ℝ)^2≤(12:ℝ)^n by exact_mod_cast count)
    rw [Real.log_pow,Real.log_pow,log12] at h
    norm_num only [Nat.cast_ofNat] at h
    apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
    linarith
  have h := Real.exp_le_exp.mpr upper
  rw [Real.exp_log (by positivity)] at h
  unfold rho
  linarith

end SumDifference.GHZGaussianRate
