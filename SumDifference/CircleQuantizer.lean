/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
noncomputable section
open scoped BigOperators Classical Pointwise Topology
open MeasureTheory MeasureTheory.Measure Metric
namespace SumDifference.Homogenization

def circleQuantizer (p : ℕ) (θ : ℝ) (z : ℤ) : ℤ :=
  ⌊(p : ℝ)*Int.fract (θ*(z : ℝ))⌋


theorem circleQuantizer_error (p : ℕ) (θ : ℝ) (z : ℤ) :
    0 ≤ (p : ℝ)*Int.fract (θ*(z : ℝ))-(circleQuantizer p θ z : ℝ) ∧
      (p : ℝ)*Int.fract (θ*(z : ℝ))-(circleQuantizer p θ z : ℝ) < 1 := by
  constructor
  · exact sub_nonneg.mpr (Int.floor_le _)
  · have h := Int.lt_floor_add_one ((p : ℝ)*Int.fract (θ*(z : ℝ)))
    dsimp only [circleQuantizer]
    linarith

/-- Rounding a linear integer row changes it only by a uniformly bounded
integer error modulo p. The row order is aX+bY throughout. -/
theorem circleQuantizer_row_error (p : ℕ) (θ : ℝ) (a b x y : ℤ) :
    ∃ e : ℤ, |(e : ℝ)| ≤ (a.natAbs : ℝ)+(b.natAbs : ℝ)+1 ∧
      (a : ZMod p)*(circleQuantizer p θ x : ZMod p)+
        (b : ZMod p)*(circleQuantizer p θ y : ZMod p) =
          (circleQuantizer p θ (a*x+b*y) : ZMod p)+(e : ZMod p) := by
  let c : ℤ → ℝ := fun z => (p : ℝ)*Int.fract (θ*(z : ℝ))-(circleQuantizer p θ z : ℝ)
  let t : ℤ := ⌊θ*((a*x+b*y : ℤ) : ℝ)⌋-a*⌊θ*(x : ℝ)⌋-b*⌊θ*(y : ℝ)⌋
  let e : ℤ := a*circleQuantizer p θ x+b*circleQuantizer p θ y-
    circleQuantizer p θ (a*x+b*y)-(p : ℤ)*t
  have he : (e : ℝ) = -(a : ℝ)*c x-(b : ℝ)*c y+c (a*x+b*y) := by
    dsimp only [e,t,c]
    simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.fract]
    ring
  refine ⟨e,?_,?_⟩
  · rw [he]
    have hc (z : ℤ) : |c z| ≤ 1 := by
      rw [abs_of_nonneg (circleQuantizer_error p θ z).1]
      exact (circleQuantizer_error p θ z).2.le
    calc
      _ ≤ |-(a : ℝ)*c x-(b : ℝ)*c y|+|c (a*x+b*y)| := abs_add_le _ _
      _ ≤ |-(a : ℝ)*c x|+|(b : ℝ)*c y|+1 :=
        add_le_add (by simpa only [sub_eq_add_neg,abs_neg] using
          (abs_add_le (-(a : ℝ)*c x) (-((b : ℝ)*c y)))) (hc _)
      _ ≤ |(a : ℝ)|+|(b : ℝ)|+1 := by
        simp only [abs_mul,abs_neg]
        have ha := mul_le_of_le_one_right (abs_nonneg (a : ℝ)) (hc x)
        have hb := mul_le_of_le_one_right (abs_nonneg (b : ℝ)) (hc y)
        linarith
      _ = _ := by simp
  · dsimp only [e,t]
    push_cast
    simp only [ZMod.natCast_self,zero_mul,sub_zero]
    ring

theorem circleQuantizer_range (p : ℕ) (hp : 0 < p) (θ : ℝ) (z : ℤ) :
    0 ≤ circleQuantizer p θ z ∧ circleQuantizer p θ z < p := by
  constructor
  · exact Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg p) (Int.fract_nonneg _))
  · have h : (circleQuantizer p θ z : ℝ) < (p : ℝ) :=
      (Int.floor_le _).trans_lt (by
        simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one (θ*(z : ℝ)))
          (Nat.cast_pos.mpr hp : (0 : ℝ) < p))
    exact_mod_cast h

def quantizedPairs (p : ℕ) (θ : ℝ) (G : Finset (ℤ × ℤ)) : Finset (ZMod p × ZMod p) :=
  G.image (fun z => ((circleQuantizer p θ z.1 : ZMod p),(circleQuantizer p θ z.2 : ZMod p)))

def modularRow (p : ℕ) (a b : ℤ) (z : ZMod p × ZMod p) : ZMod p :=
  (a : ZMod p)*z.1+(b : ZMod p)*z.2

/-- Any quantizer preserves a row image up to a fixed-size integer error
set modulo p, for every natural number p and every circle parameter θ. -/
theorem quantizedPairs_row_card (p : ℕ) (θ : ℝ) (a b : ℤ) (G : Finset (ℤ × ℤ)) :
    ((quantizedPairs p θ G).image (modularRow p a b)).card ≤
      ((G.image (fun z => a*z.1+b*z.2)).card)*(2*(a.natAbs+b.natAbs+1)+1) := by
  let K : ℕ := a.natAbs+b.natAbs+1
  let W : Finset (ZMod p) := (G.image (fun z => a*z.1+b*z.2)).image
    (fun t : ℤ => (circleQuantizer p θ t : ZMod p))
  let E : Finset (ZMod p) := (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun t : ℤ => (t : ZMod p))
  have hsub : (quantizedPairs p θ G).image (modularRow p a b) ⊆ W+E := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨e,he,heq⟩ := circleQuantizer_row_error p θ a b u.1 u.2
    apply Finset.mem_add.mpr
    refine ⟨(circleQuantizer p θ (a*u.1+b*u.2) : ZMod p),?_,(e : ZMod p),?_,heq.symm⟩
    · exact Finset.mem_image.mpr ⟨a*u.1+b*u.2,
        Finset.mem_image.mpr ⟨u,hu,rfl⟩,rfl⟩
    · apply Finset.mem_image.mpr
      refine ⟨e,Finset.mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
      · have h := (abs_le.mp he).1
        have hc : -((a.natAbs : ℝ)+(b.natAbs : ℝ)+1) = (-(K : ℤ) : ℝ) := by
          simp [K]
        rw [hc] at h
        exact_mod_cast h
      · have h := (abs_le.mp he).2
        have hc : (a.natAbs : ℝ)+(b.natAbs : ℝ)+1 = ((K : ℤ) : ℝ) := by
          simp [K]
        rw [hc] at h
        exact_mod_cast h
  have hW : W.card ≤ (G.image (fun z => a*z.1+b*z.2)).card := Finset.card_image_le
  have hE : E.card ≤ 2*K+1 := by
    have hc : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2*K+1 := by
      rw [Int.card_Icc]
      omega
    exact (Finset.card_image_le).trans hc.le
  exact (Finset.card_le_card hsub).trans ((Finset.card_add_le).trans
    (Nat.mul_le_mul hW hE))

theorem circleQuantizer_collision_norm (p : ℕ) (hp : 0 < p) (θ : ℝ) (x y : ℤ)
    (he : circleQuantizer p θ x = circleQuantizer p θ y) :
    ‖((θ*((x-y : ℤ) : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ ≤ 1/(p : ℝ) := by
  have hx := circleQuantizer_error p θ x
  have hy := circleQuantizer_error p θ y
  have hqe := congrArg (fun z : ℤ => (z : ℝ)) he
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hdiff : |Int.fract (θ*(x : ℝ))-Int.fract (θ*(y : ℝ))| ≤ 1/(p : ℝ) := by
    apply (le_div_iff₀ hp').mpr
    rw [← abs_of_pos hp',← abs_mul,abs_le]
    constructor <;> nlinarith [hx.1,hx.2,hy.1,hy.2]
  have hc : ((Int.fract (θ*(x : ℝ))-Int.fract (θ*(y : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
      ((θ*((x-y : ℤ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub,AddCircle.coe_fract,AddCircle.coe_fract]
    rw [← AddCircle.coe_sub]
    congr 1
    push_cast
    ring
  rw [← hc]
  exact (show ‖((Int.fract (θ*(x : ℝ))-Int.fract (θ*(y : ℝ)) : ℝ) : AddCircle (1 : ℝ))‖ ≤
    |Int.fract (θ*(x : ℝ))-Int.fract (θ*(y : ℝ))| from QuotientAddGroup.norm_mk_le_norm).trans hdiff

/-- Pair collisions have probability at most 2/p for a uniform circle
parameter, proved through the multiplication map and Haar measure. -/
theorem circleQuantizer_collision_measure (p : ℕ) (hp : 0 < p) (x y : ℤ) (hxy : x ≠ y) :
    (volume.restrict (Set.Ioc (0 : ℝ) 1))
      {θ : ℝ | circleQuantizer p θ x = circleQuantizer p θ y} ≤ ENNReal.ofReal (2/(p : ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let f : ℝ → AddCircle (1 : ℝ) := fun θ => ((θ*((x-y : ℤ) : ℝ) : ℝ) : AddCircle (1 : ℝ))
  have hf : MeasurePreserving f μ volume := by
    have hm := (measurePreserving_zsmul (volume : Measure (AddCircle (1 : ℝ)))
      (sub_ne_zero.mpr hxy)).comp (AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0)
    have he : f = (fun g : AddCircle (1 : ℝ) => (x-y) • g) ∘
        (fun θ : ℝ => (θ : AddCircle (1 : ℝ))) := by
      funext θ
      dsimp only [f,Function.comp_apply]
      rw [← AddCircle.coe_zsmul]
      congr 1
      simp only [zsmul_eq_mul]
      ring
    rw [he]
    convert hm using 1 <;> first | rfl | simp [μ]
  have hsub : {θ : ℝ | circleQuantizer p θ x = circleQuantizer p θ y} ⊆
      f ⁻¹' closedBall (0 : AddCircle (1 : ℝ)) (1/(p : ℝ)) := by
    intro θ hθ
    rw [Set.mem_preimage,mem_closedBall,dist_zero_right]
    exact circleQuantizer_collision_norm p hp θ x y hθ
  change μ _ ≤ _
  apply (measure_mono hsub).trans
  rw [hf.measure_preimage measurableSet_closedBall.nullMeasurableSet,AddCircle.volume_closedBall]
  apply ENNReal.ofReal_le_ofReal
  exact (min_le_right _ _).trans (by ring_nf; rfl)


theorem circleQuantizer_measurable (p : ℕ) (z : ℤ) :
    Measurable (fun θ : ℝ => circleQuantizer p θ z) := by
  unfold circleQuantizer
  measurability

theorem uniformTheta_probability :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  constructor
  simp

end SumDifference.Homogenization
