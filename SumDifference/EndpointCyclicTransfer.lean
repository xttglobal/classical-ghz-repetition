/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.EndpointResidueEncoding
import SumDifference.EndpointSubgroups
import SumDifference.EndpointPadding

/-! The weighted classical endpoint holds for all finitely supported integer
laws if and only if it holds on all finite cyclic groups. Powers of two suffice. -/

noncomputable section
open MeasureTheory Filter Foundations.Entropy Foundations.Entropy.FiniteLaw
open scoped Topology Classical BigOperators
namespace SumDifference.EndpointCyclicTransfer
open LatticeMesh GaussianEntropy Endpoint Endpoint.Subgroups EndpointCyclicLift EndpointResidueEncoding

def continuousScore (μ : Measure (ℝ×ℝ)) : ℝ :=
  score beta (measureEntropy (μ.map (rowMap (-1) 1)) volume)
    (measureEntropy μ (volume.prod volume)) (measureEntropy (μ.map (rowMap 1 1)) volume)
    (measureEntropy (μ.map (rowMap 0 1)) volume) (measureEntropy (μ.map (rowMap 1 0)) volume)

private theorem row_limit (m : ℕ) [NeZero m] (R : FiniteLaw (ZMod m × ZMod m))
    (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hm : ∫ z, f z ∂volume.prod volume = 1) (a b : ℤ) (hab : a.gcd b = 1) :
    Tendsto (fun n => entropy (map (latticeIntegerRow a b)
      (liftLaw m (latticeLawTotal f hf hc hp n) R)) - Real.log ((n:ℝ)+1)) atTop
      (𝓝 (entropy (map (residueRow a b) R) + measureEntropy
        (((volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))).map
          (rowMap (b:ℝ) (a:ℝ))) volume)) := by
  let Q := map (residueRow a b) R
  have hmass : ∑ j ∈ Q.support.attach, Q.mass j = 1 := by
    rw [Finset.sum_attach]; exact Q.sum_mass
  have hr : latticeRealRow a b = ⇑(rowMap (b:ℝ) (a:ℝ)) := by
    funext x; simp [latticeRealRow,rowMap_apply]
  have h := tendsto_finsetSum Q.support.attach (fun j _ =>
    (primitive_carry_entropy_tendsto f hf hc hp hm a b hab (conditionalCarry m R a b j)).const_mul
      (Q.mass j))
  simp only [← Finset.sum_mul,hmass,one_mul,hr] at h
  apply (h.const_add (entropy Q)).congr'
  filter_upwards [] with n
  rw [lift_row_entropy]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,hmass,one_mul,Q]
  ring

theorem score_row_limit {d j s v w : ℕ → ℝ} {D J S V W : ℝ}
    (hd : Tendsto d atTop (𝓝 D)) (hj : Tendsto j atTop (𝓝 J))
    (hs : Tendsto s atTop (𝓝 S)) (hv : Tendsto v atTop (𝓝 V)) (hw : Tendsto w atTop (𝓝 W)) :
    Tendsto (fun n => score beta (d n) (j n) (s n) (v n) (w n)) atTop
      (𝓝 (score beta D J S V W)) :=
  (((hd.const_mul (2-beta)).add (hj.const_mul (beta-1))).sub
    (hs.const_mul (beta-4/3))).sub ((hv.add hw).const_mul (2/3))

/-- The residue score is the exact additive correction to a fixed compact
mesh profile. The divergent logarithms cancel by dimension balance. -/
theorem lift_score_limit (m : ℕ) [NeZero m] (R : FiniteLaw (ZMod m × ZMod m))
    (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hm : ∫ z, f z ∂volume.prod volume = 1) :
    Tendsto (fun n => pairScore (liftLaw m (latticeLawTotal f hf hc hp n) R)) atTop
      (𝓝 (pairScore R + continuousScore
        ((volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))))) := by
  have hj := (lattice_joint_entropy_tendsto f hf hc hp hm).const_add (entropy R)
  rw [← measureEntropy_withDensity _ _ hf.measurable hp] at hj
  have hr := row_limit m R f hf hc hp hm
  have h := score_row_limit (hr 1 (-1) (by decide)) hj (hr 1 1 (by decide))
    (hr 1 0 (by decide)) (hr 0 1 (by decide))
  have nd : latticeIntegerRow 1 (-1) = fun z => z.1-z.2 := by funext z; simp [latticeIntegerRow,sub_eq_add_neg]
  have ns : latticeIntegerRow 1 1 = fun z => z.1+z.2 := by funext z; simp [latticeIntegerRow]
  have nv : latticeIntegerRow 1 0 = Prod.fst := by funext z; simp [latticeIntegerRow]
  have nw : latticeIntegerRow 0 1 = Prod.snd := by funext z; simp [latticeIntegerRow]
  have rd : @residueRow m 1 (-1) = fun z => z.1-z.2 := by funext z; simp [residueRow,sub_eq_add_neg]
  have rs : @residueRow m 1 1 = fun z => z.1+z.2 := by funext z; simp [residueRow]
  have rv : @residueRow m 1 0 = Prod.fst := by funext z; simp [residueRow]
  have rw' : @residueRow m 0 1 = Prod.snd := by funext z; simp [residueRow]
  simp only [nd,ns,nv,nw,rd,rs,rv,rw',Int.cast_one,Int.cast_neg,Int.cast_zero] at h
  convert h using 1
  · funext n
    simp only [pairScore,score,lift_entropy]
    ring
  · congr 1
    unfold pairScore continuousScore score
    ring

/-- The real Gaussian at the critical covariance has zero score. Its compact
cutoffs therefore remove the entire auxiliary mesh contribution. -/
theorem remove_compact_padding (x : ℝ) (h : ∀ f : ℝ × ℝ → ℝ, Continuous f →
    HasCompactSupport f → (∀ z, 0 ≤ f z) → (∫ z, f z ∂volume.prod volume) = 1 →
    x + continuousScore ((volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))) ≤ 0) :
    x ≤ 0 := by
  let S : Covariance := ⟨1,1,-1/2,by norm_num,by norm_num⟩
  let G := gaussianPair S 0
  have hzero : continuousScore G.law = 0 := by
    apply (gaussian_endpoint_eq G).2
    rw [show G.covariance = S from gaussianPair_covariance S 0]
    norm_num [S]
  obtain ⟨ρ,hρ,hjoint,hproj⟩ := nondegenerate_smooth_compact_entropy_approximation G
  have hlim : Tendsto (fun n => continuousScore (ρ n)) atTop (𝓝 (continuousScore G.law)) :=
    score_row_limit (hproj (-1) 1 (by norm_num)).2 hjoint (hproj 1 1 (by norm_num)).2
      (hproj 0 1 (by norm_num)).2 (hproj 1 0 (by norm_num)).2
  have hbound : ∀ n, x + continuousScore (ρ n) ≤ 0 := by
    intro n
    obtain ⟨f,hf,hc,hp,hm,he⟩ := (hρ n).2.2
    rw [he]
    exact h f hf.continuous hc hp hm
  simpa only [hzero,add_zero] using
    le_of_tendsto (hlim.const_add x) (Eventually.of_forall hbound)

theorem cyclic_of_integer (h : ∀ p : FiniteLaw (ℤ×ℤ), pairScore p ≤ 0)
    (m : ℕ) [NeZero m] (R : FiniteLaw (ZMod m × ZMod m)) : pairScore R ≤ 0 := by
  apply remove_compact_padding
  intro f hf hc hp hm
  exact le_of_tendsto (lift_score_limit m R f hf hc hp hm) (Eventually.of_forall (fun _ => h _))

private def reducePair (m : ℕ) (z : ℤ×ℤ) : ZMod m × ZMod m := (z.1,z.2)

/-- Simultaneous exact modular preservation of a finite entropy profile for
every sufficiently large modulus, including powers of two. -/
theorem modular_profile_eventually (P : FiniteLaw (ℤ×ℤ)) :
    ∀ᶠ m in atTop, pairScore (map (reducePair m) P) = pairScore P := by
  classical
  let F : Fin 4 → (ℤ×ℤ → ℤ) := ![Prod.fst,Prod.snd,fun z => z.1+z.2,fun z => z.1-z.2]
  let A := Finset.univ.biUnion (fun i : Fin 4 => P.support.image (F i))
  let M := (A ×ˢ A).sup (fun xy => (xy.2-xy.1).natAbs)
  filter_upwards [eventually_gt_atTop M] with m hm
  let c := fun x : ℤ => (x : ZMod m)
  have inj : Set.InjOn c (A : Set ℤ) := by
    intro x hx y hy hxy
    have hxyA : (x,y) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨hx,hy⟩
    have hlt : (y-x).natAbs < m :=
      (Finset.le_sup (f := fun xy : ℤ×ℤ => (xy.2-xy.1).natAbs) hxyA).trans_lt hm
    have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub x y m).mp hxy
    have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simpa using hlt)
    omega
  have sub (i : Fin 4) : (P.support.image (F i) : Set ℤ) ⊆ (A : Set ℤ) := by
    intro x hx
    change x ∈ Finset.univ.biUnion (fun i : Fin 4 => P.support.image (F i))
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩
  have hj : Set.InjOn (reducePair m) (P.support : Set _) := by
    intro x hx y hy he
    have hs (i : Fin 4) (z) (hz : z ∈ P.support) : F i z ∈ A :=
      sub i (Finset.mem_image_of_mem _ hz)
    exact Prod.ext (inj (hs 0 x hx) (hs 0 y hy) (congrArg Prod.fst he))
      (inj (hs 1 x hx) (hs 1 y hy) (congrArg Prod.snd he))
  have row (i : Fin 4) : entropy (map (c ∘ F i) P) = entropy (map (F i) P) := by
    rw [← map_comp]
    apply entropy_map_of_injOn
    apply inj.mono
    simpa only [Set.subset_def,Finset.mem_coe,support_map,Finset.mem_image] using sub i
  have hf (i : Fin 4) (g : ZMod m × ZMod m → ZMod m)
      (hg : g ∘ reducePair m = c ∘ F i) :
      entropy (map g (map (reducePair m) P)) = entropy (map (F i) P) := by
    rw [map_comp,hg,row]
  unfold pairScore
  rw [entropy_map_of_injOn _ _ hj, hf 3 (fun z => z.1-z.2) (by
    funext z; simp [reducePair,c,F]), hf 2 (fun z => z.1+z.2) (by
    funext z; simp [reducePair,c,F]), hf 0 Prod.fst rfl, hf 1 Prod.snd rfl]
  rfl

/-- Testing only the nontrivial cyclic 2-groups is equivalent to the universal
integer endpoint inequality. -/
theorem integer_iff_cyclic_two_powers :
    (∀ p : FiniteLaw (ℤ×ℤ), pairScore p ≤ 0) ↔
      ∀ k : ℕ, ∀ r : FiniteLaw (ZMod (2^(k+1)) × ZMod (2^(k+1))), pairScore r ≤ 0 := by
  constructor
  · intro h k r
    exact cyclic_of_integer h _ r
  · intro h p
    obtain ⟨M,hM⟩ := eventually_atTop.1 (modular_profile_eventually p)
    have hz : M ≤ 2^(M+1) := by grind [Nat.lt_two_pow_self (n := M+1)]
    rw [← hM _ hz]
    exact h M _

theorem integer_iff_all_cyclic :
    (∀ p : FiniteLaw (ℤ×ℤ), pairScore p ≤ 0) ↔
      ∀ m : ℕ, 2 ≤ m → ∀ r : FiniteLaw (ZMod m × ZMod m), pairScore r ≤ 0 := by
  constructor
  · intro h m hm r
    letI : NeZero m := ⟨by omega⟩
    exact cyclic_of_integer h m r
  · intro h
    apply integer_iff_cyclic_two_powers.mpr
    intro k r
    exact h _ (by have := (k+1).lt_two_pow_self; omega) r

private theorem integer_pair_score (p : FiniteLaw (ℤ × ℤ)) : pairScore p = lawScore p := by
  have reindex (a b : ℤ) (g : ℤ × ℤ → ℤ)
      (hg : Homogenization.rationalRow ((a:ℚ),(b:ℚ)) = (fun n : ℤ => (n:ℚ)) ∘ g) :
      rowH p ((a:ℚ),(b:ℚ)) = entropy (map g p) := by
    rw [rowH,hg,← map_comp,entropy_map_of_injective _ _ Int.cast_injective]
  have hd := reindex 1 (-1) (fun z => z.1-z.2) (by
    funext z; simp [Homogenization.rationalRow,sub_eq_add_neg])
  have hs := reindex 1 1 (fun z => z.1+z.2) (by funext z; simp [Homogenization.rationalRow])
  have hv := reindex 1 0 Prod.fst (by funext z; simp [Homogenization.rationalRow])
  have hw := reindex 0 1 Prod.snd (by funext z; simp [Homogenization.rationalRow])
  norm_num only [Int.cast_neg,Int.cast_one,Int.cast_zero] at hd hs hv hw
  rw [pairScore,lawScore,hd,hs,hv,hw]

open Foundations.Entropy.RationalGL2 in
/-- The original classical exponent has the conjectured value exactly when
the weighted inequality holds for every law on every finite cyclic 2-group. -/
theorem classical_SD_iff_cyclic_two_powers
    (valid : ValidSlopeSystem standardInputs ((-1:ℚ):Slope)) :
    SD standardInputs ((-1:ℚ):Slope) valid = beta ↔
      ∀ k : ℕ, ∀ r : FiniteLaw (ZMod (2^(k+1)) × ZMod (2^(k+1))), pairScore r ≤ 0 := by
  rw [← integer_iff_cyclic_two_powers]
  simp only [integer_pair_score]
  exact (classical_SD_iff_weighted_regular valid).trans weighted_iff_regular_subpower.symm

end SumDifference.EndpointCyclicTransfer
