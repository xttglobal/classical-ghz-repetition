/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.EndpointCyclicTransfer
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! The critical entropy inequality survives reduction of any one integer
coordinate modulo any positive integer, with arbitrary dependent side data. -/
noncomputable section
open MeasureTheory Filter Foundations.Entropy Foundations.Entropy.FiniteLaw
open scoped Topology Classical BigOperators
namespace SumDifference.EndpointTaggedTransfer
open LatticeMesh GaussianEntropy Endpoint Endpoint.Subgroups EndpointCyclicLift
open EndpointResidueEncoding EndpointCyclicTransfer

variable {G : Type*} [AddCommGroup G]

def Valid (G : Type*) [AddCommGroup G] : Prop :=
  ∀ p : FiniteLaw (G×G), pairScore p ≤ 0

private def lin (a b : ℤ) (z : G×G) : G := a • z.1 + b • z.2
private theorem hd : @lin G _ 1 (-1) = fun z => z.1-z.2 := by funext z; simp [lin,sub_eq_add_neg]
private theorem hs : @lin G _ 1 1 = fun z => z.1+z.2 := by funext z; simp [lin]
private theorem hv : @lin G _ 1 0 = Prod.fst := by funext z; simp [lin]
private theorem hw : @lin G _ 0 1 = Prod.snd := by funext z; simp [lin]
private def E (m : ℕ) (x : ℤ × (G × ZMod m)) : G × ℤ := (x.2.1,encode m (x.1,x.2.2))

omit [AddCommGroup G] in
private theorem injE (m : ℕ) [NeZero m] : Function.Injective (@E G m) := by
  rintro ⟨n,g,r⟩ ⟨k,h,s⟩ eq
  have hgr : g = h := congrArg Prod.fst eq
  have hrs : (n,r) = (k,s) := encode_injective m (congrArg Prod.snd eq)
  cases hgr; cases hrs; rfl

private def encodeBoth (m : ℕ) (z : (ℤ×ℤ) × ((G×ZMod m)×(G×ZMod m))) :=
  (E m (z.1.1,z.2.1),E m (z.1.2,z.2.2))

private def liftBoth (m : ℕ) (U : FiniteLaw (ℤ×ℤ)) (R : FiniteLaw ((G×ZMod m)×(G×ZMod m))) :=
  map (encodeBoth m) (prod U R)

omit [AddCommGroup G] in
private theorem joint (m : ℕ) [NeZero m] (U : FiniteLaw (ℤ×ℤ)) (R : FiniteLaw ((G×ZMod m)×(G×ZMod m))) :
    entropy (liftBoth m U R) = entropy U + entropy R := by
  rw [liftBoth, entropy_map_of_injective, entropy_prod]
  rintro ⟨⟨x,y⟩,⟨g,h⟩⟩ ⟨⟨u,v⟩,⟨i,j⟩⟩ he
  have h1 : (x,g) = (u,i) := injE m (congrArg Prod.fst he)
  have h2 : (y,h) = (v,j) := injE m (congrArg Prod.snd he)
  cases h1; cases h2; rfl

private def data (m : ℕ) (a b : ℤ) (r : (G×ZMod m)×(G×ZMod m)) : ℤ × (G × ZMod m) :=
  ((carryPair m a b (r.1.2,r.2.2)).1,lin a b r)

private theorem row_identity (m : ℕ) [NeZero m] (a b : ℤ)
    (z : (ℤ×ℤ) × ((G×ZMod m)×(G×ZMod m))) :
    lin a b (encodeBoth m z) = E m (latticeIntegerRow a b z.1+(data m a b z.2).1,
      (data m a b z.2).2) := by
  apply Prod.ext
  · rfl
  · change a • encode m (z.1.1,z.2.1.2) + b • encode m (z.1.2,z.2.2.2) =
      encode m (_, a • z.2.1.2 + b • z.2.2.2)
    simpa only [data,zsmul_eq_mul,Int.cast_id,encodePair,latticeIntegerRow,residueRow]
      using row_encode m a b (z.1,(z.2.1.2,z.2.2.2))

private theorem row_limit (m : ℕ) [NeZero m] (R : FiniteLaw ((G×ZMod m)×(G×ZMod m)))
    (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hm : ∫ z, f z ∂volume.prod volume = 1) (a b : ℤ) (hab : a.gcd b = 1) :
    Tendsto (fun n => entropy (map (lin a b) (liftBoth m (latticeLawTotal f hf hc hp n) R)) -
      Real.log ((n:ℝ)+1)) atTop (𝓝 (entropy (map (lin a b) R) + measureEntropy
        (((volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))).map
          (rowMap (b:ℝ) (a:ℝ))) volume)) := by
  let q := map (data m a b) R
  have hq : snd q = map (lin a b) R := by rw [snd,map_comp]; rfl
  have mass : ∑ j ∈ (snd q).support.attach, (snd q).mass j = 1 := by
    rw [Finset.sum_attach]; exact (snd q).sum_mass
  have hr : latticeRealRow a b = ⇑(rowMap (b:ℝ) (a:ℝ)) := by
    funext x; simp [latticeRealRow,rowMap_apply]
  have h := tendsto_finsetSum (snd q).support.attach (fun j _ =>
    (primitive_carry_entropy_tendsto f hf hc hp hm a b hab (conditional q j j.property)).const_mul
      ((snd q).mass j))
  simp only [← Finset.sum_mul,mass,one_mul,hr] at h
  rw [← hq]
  apply (h.const_add (entropy (snd q))).congr'
  filter_upwards [] with n
  let U := latticeLawTotal f hf hc hp n
  have idlaw : map (lin a b) (liftBoth m U R) =
      map (fun z : ℤ × ((G×ZMod m)×(G×ZMod m)) => E m (z.1+(data m a b z.2).1,(data m a b z.2).2))
        (prod (map (latticeIntegerRow a b) U) R) := by
    rw [show prod (map (latticeIntegerRow a b) U) R =
      map (Prod.map (latticeIntegerRow a b) id) (prod U R) by rw [Ruzsa.map_prod]; simp]
    unfold liftBoth
    simp only [map_comp]
    exact congrArg (fun k => map k (prod U R)) (funext (row_identity m a b))
  rw [idlaw,independent_tagged_entropy _ _ _ _ (injE m)]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,mass,one_mul,q]
  ring

private theorem continuous_limit (m : ℕ) [NeZero m] (R : FiniteLaw ((G×ZMod m)×(G×ZMod m)))
    (f : ℝ×ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    (hm : ∫ z, f z ∂volume.prod volume = 1) :
    Tendsto (fun n => pairScore (liftBoth m (latticeLawTotal f hf hc hp n) R)) atTop
      (𝓝 (pairScore R + continuousScore ((volume.prod volume).withDensity (fun z => ENNReal.ofReal (f z))))) := by
  have hj := (lattice_joint_entropy_tendsto f hf hc hp hm).const_add (entropy R)
  rw [← measureEntropy_withDensity _ _ hf.measurable hp] at hj
  have h := score_row_limit (row_limit m R f hf hc hp hm 1 (-1) (by decide)) hj
    (row_limit m R f hf hc hp hm 1 1 (by decide)) (row_limit m R f hf hc hp hm 1 0 (by decide))
    (row_limit m R f hf hc hp hm 0 1 (by decide))
  simp only [hd,hs,hv,hw,Int.cast_one,Int.cast_neg,Int.cast_zero] at h
  convert h using 1
  · funext n; simp only [pairScore,score,joint]; ring
  · congr 1; unfold pairScore continuousScore score; ring

/-- Reduction of an integer coordinate preserves the sharp inequality in
the presence of any dependent abelian-group coordinate. -/
theorem reduce_integer_coordinate (m : ℕ) [NeZero m] (h : Valid (G×ℤ)) : Valid (G×ZMod m) := by
  intro R
  apply remove_compact_padding
  intro f hf hc hp hm
  exact le_of_tendsto (continuous_limit m R f hf hc hp hm) (Eventually.of_forall (fun _ => h _))
end SumDifference.EndpointTaggedTransfer
