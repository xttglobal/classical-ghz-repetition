/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.EndpointIncidence
import SumDifference.Ruzsa

/-! A Gaussian tangent argument for the necessity of the three fixed
weights, using independent radix products of finite laws. -/

noncomputable section
open scoped Classical Topology BigOperators
open Filter MeasureTheory Foundations.Entropy Foundations.Entropy.FiniteLaw
open SumDifference.Homogenization SumDifference.LatticeMesh SumDifference.GaussianEntropy
namespace SumDifference.Endpoint

private def word (u : (ℤ × ℤ) × (ℤ × ℤ)) : Fin 2 → ℤ × ℤ := ![u.1,u.2]
private def pairWord (u : ℚ × ℚ) : Fin 2 → ℚ := ![u.1,u.2]

/-- An integer pair realizes the sum of two finite entropy profiles.
One integer base suffices for all four forms and the joint law. -/
theorem add_profiles (p q : FiniteLaw (ℤ × ℤ)) :
    ∃ z : FiniteLaw (ℤ × ℤ), entropy z = entropy p + entropy q ∧
      ∀ r ∈ rows, rowH z r = rowH p r + rowH q r := by
  let P := prod p q
  let A := rows.biUnion (fun r => P.support.image (fun u => rationalRow r ∘ word u))
  obtain ⟨B,hB⟩ := exists_integer_word_encoding 2 A
  let enc := fun u => integerPairEncode B (word u)
  have mem (u) (hu : u ∈ P.support) (r) (hr : r ∈ rows) :
      rationalRow r ∘ word u ∈ A :=
    Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨u,hu,rfl⟩⟩
  have eqw {u v} (hu : u ∈ P.support) (hv : v ∈ P.support) (r) (hr : r ∈ rows)
      (h : rationalRow r (enc u) = rationalRow r (enc v)) :
      rationalRow r ∘ word u = rationalRow r ∘ word v :=
    hB (mem u hu r hr) (mem v hv r hr) (by simpa only [enc,rationalRow_encode] using h)
  have inj : Set.InjOn enc (P.support : Set _) := by
    rintro ⟨⟨u,v⟩,⟨w,x⟩⟩ hu ⟨⟨u',v'⟩,⟨w',x'⟩⟩ hv h
    have hx := eqw hu hv (1,0) (by norm_num [rows]) (congrArg (rationalRow (1,0)) h)
    have hy := eqw hu hv (0,1) (by norm_num [rows]) (congrArg (rationalRow (0,1)) h)
    have x0 := congrFun hx 0
    have x1 := congrFun hx 1
    have y0 := congrFun hy 0
    have y1 := congrFun hy 1
    simp [word,rationalRow] at x0 x1 y0 y1
    simp [x0,x1,y0,y1]
  refine ⟨map enc P,(entropy_map_of_injOn _ _ inj).trans (entropy_prod p q),?_⟩
  intro r hr
  let f := rationalRow r
  let Q := map (Prod.map f f) P
  let pack := fun u : ℚ × ℚ => rationalWordEncode B (pairWord u)
  have hword (u) : pairWord (Prod.map f f u) = rationalRow r ∘ word u := by
    funext i; fin_cases i <;> rfl
  have hmem (u) (hu : u ∈ Q.support) : pairWord u ∈ A := by
    obtain ⟨u',hu',rfl⟩ := Finset.mem_image.mp (show u ∈ P.support.image (Prod.map f f) by simpa [Q] using hu)
    rw [hword]
    exact mem u' hu' r hr
  have hi : Set.InjOn pack (Q.support : Set _) := by
    intro u hu v hv h
    have he := hB (hmem u hu) (hmem v hv) h
    exact Prod.ext (congrFun he 0) (congrFun he 1)
  have hf : f ∘ enc = pack ∘ Prod.map f f := by
    funext u
    change rationalRow r (integerPairEncode B (word u)) = rationalWordEncode B (pairWord (Prod.map f f u))
    rw [rationalRow_encode,hword]
  change entropy (map f (map enc P)) = _
  rw [map_comp,hf,← map_comp,entropy_map_of_injOn pack Q hi]
  unfold Q P
  rw [Ruzsa.map_prod,entropy_prod]
  rfl

/- The slack coordinates have the same scalar output and joint terms. -/
private def rr : Fin 3 → ℤ × ℤ := ![(1,0),(0,1),(1,1)]
private def liftRow (r : ℤ × ℤ) : Row := ((r.1:ℚ),(r.2:ℚ))
private def slack (j d : ℝ) (h : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => beta*h i-((2-beta)*d+(beta-1)*j)
private def discreteSlack (p : FiniteLaw (ℤ × ℤ)) := slack (entropy p) (rowH p (1,-1))
  (fun i => rowH p (liftRow (rr i)))
private def continuousSlack (μ : Measure (ℝ × ℝ)) := slack (measureEntropy μ (volume.prod volume))
  (measureEntropy (μ.map (rowMap (-1) 1)) volume)
  (fun i => measureEntropy (μ.map (rowMap ((rr i).2:ℝ) ((rr i).1:ℝ))) volume)
private def peak (v : Fin 3 → ℝ) := max (v 0) (max (v 1) (v 2))

private theorem rr_mem (i : Fin 3) : liftRow (rr i) ∈ rows := by
  fin_cases i <;> norm_num [rr,liftRow,rows]

private theorem sum_slacks (p q : FiniteLaw (ℤ × ℤ)) :
    ∃ z, discreteSlack z = discreteSlack p + discreteSlack q := by
  obtain ⟨z,hj,hr⟩ := add_profiles p q
  refine ⟨z,?_⟩
  funext i
  simp only [Pi.add_apply,discreteSlack,slack,hj,hr _ (rr_mem i),
    hr _ (by norm_num [rows] : ((1,-1):Row) ∈ rows)]
  ring

private theorem add_copies (p q : FiniteLaw (ℤ × ℤ)) (n : ℕ) :
    ∃ z, discreteSlack z = fun i => discreteSlack p i + (n:ℝ)*discreteSlack q i := by
  induction n with
  | zero => exact ⟨p,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨z,hz⟩ := sum_slacks w q
    refine ⟨z,?_⟩
    ext i
    simp [hz,hw,add_mul,add_assoc]

private theorem finite_peak
    (valid : ValidSlopeSystem RationalGL2.standardInputs ((-1:ℚ):Slope))
    (h : SD RationalGL2.standardInputs ((-1:ℚ):Slope) valid = beta)
    (p : FiniteLaw (ℤ × ℤ)) : 0 ≤ peak (discreteSlack p) := by
  have hu := (max_iff_regular_subpower beta).2 ((classical_SD_eq_iff_regular_subpower valid).1 h) p
  unfold maxLawScore maxScore at hu
  have hb := (show 0 ≤ beta by linarith [beta_bounds.1])
  change 0 ≤ max (beta*rowH p (1,0)-_) (max (beta*rowH p (0,1)-_) (beta*rowH p (1,1)-_))
  simp only [max_sub_sub_right,← mul_max_of_nonneg _ _ hb]
  linarith

private theorem rowH_mesh (p : FiniteLaw (ℤ × ℤ)) (r : ℤ × ℤ) :
    rowH p (liftRow r) = entropy (map (latticeIntegerRow r.1 r.2) p) := by
  have h := entropy_map_of_injective (fun n : ℤ => (n:ℚ)) (map (latticeIntegerRow r.1 r.2) p)
    Int.cast_injective
  have e : rationalRow (liftRow r) = (fun n : ℤ => (n:ℚ)) ∘ latticeIntegerRow r.1 r.2 := by
    funext z
    simp [rationalRow,liftRow,latticeIntegerRow]
  unfold rowH
  rw [e,← map_comp]
  exact h

private theorem mesh_slack (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hp : ∀ z, 0 ≤ f z) (hm : ∫ z, f z ∂volume.prod volume = 1) :
    Tendsto (fun n => discreteSlack (integerMeshLaw f hf hc hp n)) atTop
      (𝓝 (continuousSlack ((volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hprim : Int.gcd (rr i).1 (rr i).2 = 1 := by fin_cases i <;> decide
  have hi := lattice_primitive_entropy_nat_scale f hf hc hp hm _ _ hprim
  have hd := lattice_primitive_entropy_nat_scale f hf hc hp hm 1 (-1) (by decide)
  have hj := lattice_joint_measure_entropy f hf hc hp hm
  have lim := (hi.const_mul beta).sub ((hd.const_mul (2-beta)).add (hj.const_mul (beta-1)))
  have e (a b : ℤ) : latticeRealRow a b = ⇑(rowMap (b:ℝ) (a:ℝ)) := by
    funext z
    simp [latticeRealRow,rowMap_apply]
  rw [e,e] at lim
  simp only [Int.cast_one,Int.cast_neg] at lim
  apply lim.congr'
  filter_upwards [] with n
  unfold discreteSlack slack
  dsimp only
  simp only [show ((1,-1):Row) = liftRow (1,-1) by norm_num [liftRow],rowH_mesh]
  ring

private theorem gaussian_slack_limit (G : NondegenerateGaussianPair) :
    ∃ ρ : ℕ → Measure (ℝ × ℝ),
      (∀ n, ∃ f : ℝ × ℝ → ℝ, Continuous f ∧ HasCompactSupport f ∧
        (∀ z, 0 ≤ f z) ∧ (∫ z, f z ∂volume.prod volume = 1) ∧
        ρ n = (volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))) ∧
      Tendsto (fun n => continuousSlack (ρ n)) atTop (𝓝 (continuousSlack G.law)) := by
  obtain ⟨ρ,hρ,hj,hr⟩ := nondegenerate_smooth_compact_entropy_approximation G
  refine ⟨ρ,?_,tendsto_pi_nhds.mpr (fun i => ?_)⟩
  · intro n
    obtain ⟨f,hf,hc,hp,hm,he⟩ := (hρ n).2.2
    exact ⟨f,hf.continuous,hc,hp,hm,he⟩
  · have hn : ((rr i).2:ℝ) ≠ 0 ∨ ((rr i).1:ℝ) ≠ 0 := by fin_cases i <;> norm_num [rr]
    have hi := (hr _ _ hn).2
    have hd := (hr (-1) 1 (by norm_num)).2
    exact (hi.const_mul beta).sub ((hd.const_mul (2-beta)).add (hj.const_mul (beta-1)))

/-- A finite law and any integer number of continuous Gaussian blocks
satisfy the homogeneous maximum test jointly if the ordinary endpoint holds. -/
theorem gaussian_padding
    (valid : ValidSlopeSystem RationalGL2.standardInputs ((-1:ℚ):Slope))
    (h : SD RationalGL2.standardInputs ((-1:ℚ):Slope) valid = beta)
    (p : FiniteLaw (ℤ × ℤ)) (n : ℕ) (G : NondegenerateGaussianPair) :
    0 ≤ peak (fun i => discreteSlack p i+(n:ℝ)*continuousSlack G.law i) := by
  let T := fun x : Fin 3 → ℝ => peak (fun i => discreteSlack p i+(n:ℝ)*x i)
  have hT : Continuous T := by unfold T peak; fun_prop
  have hfinite (q : FiniteLaw (ℤ × ℤ)) : 0 ≤ T (discreteSlack q) := by
    obtain ⟨z,hz⟩ := add_copies p q n
    have hp := finite_peak valid h z
    rwa [hz] at hp
  obtain ⟨ρ,hρ,hlim⟩ := gaussian_slack_limit G
  apply ge_of_tendsto' (hT.continuousAt.tendsto.comp hlim)
  intro j
  obtain ⟨f,hf,hc,hp,hm,he⟩ := hρ j
  change 0 ≤ T (continuousSlack (ρ j))
  rw [he]
  exact ge_of_tendsto' (hT.continuousAt.tendsto.comp (mesh_slack f hf hc hp hm)) (fun k => hfinite _)

private def outSlope (u : Fin 3 → ℝ) := 2*u 0+2*u 1-u 2
private def detSlope (u : Fin 3 → ℝ) := (u 0+u 1+u 2)/2
private def detQuad (u : Fin 3 → ℝ) := u 0*u 1-((u 2-u 0-u 1)/2)^2
private def detPath (u : Fin 3 → ℝ) (t : ℝ) := 3/4+t*detSlope u+t^2*detQuad u
private def curve (u : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :=
  beta/2*Real.log (1+t*u i) - ((2-beta)/2*Real.log (3+t*outSlope u) +
    (beta-1)/2*Real.log (detPath u t))
private def directional (u : Fin 3 → ℝ) (i : Fin 3) :=
  beta/2*u i - ((u 0+u 1)/3+(beta/2-2/3)*u 2)

private theorem curve_zero (u : Fin 3 → ℝ) (i : Fin 3) : curve u i 0 = 0 := by
  simp only [curve,detPath,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,Real.log_one,mul_zero]
  rw [Real.log_div (by norm_num : (3:ℝ)≠0) (by norm_num : (4:ℝ)≠0)]
  linarith only [beta_identity]

private theorem curve_derivative (u : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (curve u i) (directional u i) 0 := by
  have aff (a k : ℝ) : HasDerivAt (fun t : ℝ => a+t*k) k 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const k).const_add a
  have hdet : HasDerivAt (detPath u) (detSlope u) 0 := by
    convert (aff (3/4) (detSlope u)).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (detQuad u)) using 1 <;>
      first | rfl | (dsimp [detPath]; ring)
  have hi := ((aff 1 (u i)).log (by norm_num)).const_mul (beta/2)
  have hd := ((aff 3 (outSlope u)).log (by norm_num)).const_mul ((2-beta)/2)
  have hj := (hdet.log (by norm_num [detPath])).const_mul ((beta-1)/2)
  convert hi.sub (hd.add hj) using 1 <;>
    first | rfl | (dsimp [curve,directional,outSlope,detSlope,detPath]; ring)

private theorem realize_curve (u : Fin 3 → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ G : NondegenerateGaussianPair,
      continuousSlack G.law = fun i => curve u i t := by
  have dx : Continuous (fun t : ℝ => 1+t*u 0) := by fun_prop
  have dd : Continuous (detPath u) := by unfold detPath; fun_prop
  have hx : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+t*u 0 :=
    dx.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by norm_num))
  have hΔ : ∀ᶠ t in 𝓝 (0:ℝ), 0 < detPath u t :=
    dd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by norm_num [detPath]))
  filter_upwards [hx,hΔ] with t hxt hdt
  let S : Covariance := ⟨1+t*u 0,1+t*u 1,(-1+t*(u 2-u 0-u 1))/2,hxt,by
    convert hdt using 1
    unfold detPath detSlope detQuad
    ring⟩
  let G := gaussianPair S (0,0)
  have hc : G.covariance = S := gaussianPair_covariance _ _
  have hi (i : Fin 3) : S.variance ((rr i).2:ℝ) ((rr i).1:ℝ) = 1+t*u i := by
    fin_cases i <;> simp [rr,Covariance.variance,S]
    ring
  have hd : S.variance (-1) 1 = 3+t*outSlope u := by unfold Covariance.variance S outSlope; ring
  have hj : S.det = detPath u t := by unfold Covariance.det S detPath detSlope detQuad; ring
  refine ⟨G,?_⟩
  funext i
  have hnon : ((rr i).2:ℝ) ≠ 0 ∨ ((rr i).1:ℝ) ≠ 0 := by fin_cases i <;> norm_num [rr]
  unfold continuousSlack slack curve
  dsimp only
  rw [nondegenerate_projection_entropy G hnon,
    nondegenerate_projection_entropy G (by norm_num : (-1:ℝ) ≠ 0 ∨ (1:ℝ) ≠ 0),
    nondegenerate_joint_entropy,hc,hi,hd,hj]
  ring

/-- The ordinary endpoint forces the unique Gaussian tangent weights. -/
theorem weighted_of_classical_SD
    (valid : ValidSlopeSystem RationalGL2.standardInputs ((-1:ℚ):Slope))
    (h : SD RationalGL2.standardInputs ((-1:ℚ):Slope) valid = beta)
    (p : FiniteLaw (ℤ × ℤ)) : lawScore p ≤ 0 := by
  let u := fun i => -2*rowH p (liftRow (rr i))
  let τ := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have hτ : Tendsto τ atTop (𝓝 (0:ℝ)) := by
    simpa only [τ,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hpunct : Tendsto τ atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ,Eventually.of_forall (fun n => by simp [τ]; positivity)⟩
  have hlim (i : Fin 3) :
      Tendsto (fun n : ℕ => discreteSlack p i + ((n:ℝ)+1)*curve u i (τ n))
        atTop (𝓝 (discreteSlack p i+directional u i)) := by
    have hl := ((curve_derivative u i).tendsto_slope_zero.comp hpunct).const_add (discreteSlack p i)
    simpa [Function.comp_def,curve_zero,τ,smul_eq_mul] using hl
  have he : ∀ᶠ n : ℕ in atTop, 0 ≤ peak (fun i => discreteSlack p i+((n:ℝ)+1)*curve u i (τ n)) := by
    filter_upwards [hτ.eventually (realize_curve u)] with n hn
    obtain ⟨G,hG⟩ := hn
    simpa only [hG,Nat.cast_add,Nat.cast_one] using gaussian_padding valid h p (n+1) G
  have hpeak := ge_of_tendsto ((hlim 0).max ((hlim 1).max (hlim 2))) he
  have hi (i : Fin 3) : discreteSlack p i+directional u i = -lawScore p := by
    have h₀ : liftRow (rr 0) = (1,0) := by decide
    have h₁ : liftRow (rr 1) = (0,1) := by decide
    have h₂ : liftRow (rr 2) = (1,1) := by decide
    unfold discreteSlack slack directional lawScore score
    simp only [u,h₀,h₁,h₂]
    ring
  rw [hi,hi,hi,max_self,max_self] at hpeak
  linarith

open Foundations.Entropy.RationalGL2 in
theorem classical_SD_iff_weighted_regular
    (valid : ValidSlopeSystem standardInputs ((-1:ℚ):Slope)) :
    SD standardInputs ((-1:ℚ):Slope) valid = beta ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ G : Grid, G.Nonempty → Regular G →
        setScore G ≤ C + ε*Real.log (G.card:ℝ) :=
  ⟨fun h => weighted_iff_regular_subpower.mp (weighted_of_classical_SD valid h),
    fun h => classical_SD_of_regular_subpower h valid⟩

end SumDifference.Endpoint
