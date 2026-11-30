/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.CircleQuantizer
noncomputable section
open scoped BigOperators Classical Topology
open MeasureTheory
namespace SumDifference.Homogenization

def thetaMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 1)
instance thetaMeasure_probability : IsProbabilityMeasure thetaMeasure := uniformTheta_probability

def collisionIndicator (p : ℕ) (x y : ℤ) (θ : ℝ) : ℝ :=
  if circleQuantizer p θ x = circleQuantizer p θ y then 1 else 0

theorem collisionSet_measurable (p : ℕ) (x y : ℤ) :
    MeasurableSet {θ : ℝ | circleQuantizer p θ x = circleQuantizer p θ y} :=
  measurableSet_eq_fun (circleQuantizer_measurable p x) (circleQuantizer_measurable p y)

theorem collisionIndicator_eq (p : ℕ) (x y : ℤ) :
    collisionIndicator p x y =
      {θ : ℝ | circleQuantizer p θ x = circleQuantizer p θ y}.indicator (fun _ => (1 : ℝ)) := by
  funext θ
  simp only [collisionIndicator,Set.indicator_apply,Set.mem_setOf_eq]

theorem collisionIndicator_integrable (p : ℕ) (x y : ℤ) :
    Integrable (collisionIndicator p x y) thetaMeasure := by
  rw [collisionIndicator_eq]
  exact (integrable_const 1).indicator (collisionSet_measurable p x y)

theorem collisionIndicator_integral (p : ℕ) (hp : 0 < p) (x y : ℤ) (hxy : x ≠ y) :
    ∫ θ, collisionIndicator p x y θ ∂thetaMeasure ≤ 2/(p : ℝ) := by
  rw [collisionIndicator_eq]
  change (∫ θ, {θ : ℝ | circleQuantizer p θ x = circleQuantizer p θ y}.indicator 1 θ ∂thetaMeasure) ≤ _
  rw [integral_indicator_one (collisionSet_measurable p x y)]
  have he := circleQuantizer_collision_measure p hp x y hxy
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Number of collisions with the remaining symbols of a finite alphabet. -/
def collisionScore (p : ℕ) (θ : ℝ) (S : Finset ℤ) (x : ℤ) : ℝ :=
  ∑ y ∈ S.erase x, collisionIndicator p y x θ

def collisionFree (p : ℕ) (θ : ℝ) (S : Finset ℤ) (x : ℤ) : Prop :=
  ∀ y ∈ S.erase x, circleQuantizer p θ y ≠ circleQuantizer p θ x

theorem collisionScore_nonneg (p : ℕ) (θ : ℝ) (S : Finset ℤ) (x : ℤ) :
    0 ≤ collisionScore p θ S x := by
  apply Finset.sum_nonneg
  intro y hy
  dsimp only [collisionIndicator]
  split_ifs <;> norm_num

theorem collisionScore_integrable (p : ℕ) (S : Finset ℤ) (x : ℤ) :
    Integrable (fun θ => collisionScore p θ S x) thetaMeasure :=
  integrable_finsetSum _ (fun y _ => collisionIndicator_integrable p y x)

theorem collisionScore_integral (p : ℕ) (hp : 0 < p) (S : Finset ℤ) (x : ℤ) :
    ∫ θ, collisionScore p θ S x ∂thetaMeasure ≤ (S.card : ℝ)*(2/(p : ℝ)) := by
  rw [show (fun θ => collisionScore p θ S x) =
    (fun θ => ∑ y ∈ S.erase x, collisionIndicator p y x θ) from rfl]
  rw [integral_finsetSum _ (fun y _ => collisionIndicator_integrable p y x)]
  calc
    _ ≤ ∑ _ ∈ S.erase x, (2/(p : ℝ)) := Finset.sum_le_sum (fun y hy =>
      collisionIndicator_integral p hp y x (Finset.mem_erase.mp hy).1)
    _ = ((S.erase x).card : ℝ)*(2/(p : ℝ)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le)
      (by positivity)

theorem collisionScore_ge_bad (p : ℕ) (θ : ℝ) (S : Finset ℤ) (x : ℤ) :
    (if collisionFree p θ S x then (0 : ℝ) else 1) ≤ collisionScore p θ S x := by
  by_cases hfree : collisionFree p θ S x
  · rw [if_pos hfree]
    exact collisionScore_nonneg p θ S x
  · rw [if_neg hfree]
    unfold collisionFree at hfree
    push Not at hfree
    obtain ⟨y,hy,he⟩ := hfree
    have hpos : collisionIndicator p y x θ = 1 := by rw [collisionIndicator,if_pos he]
    rw [← hpos]
    unfold collisionScore
    apply Finset.single_le_sum (s := S.erase x) (f := fun y => collisionIndicator p y x θ)
    · intro v hv
      dsimp only [collisionIndicator]
      split_ifs <;> norm_num
    · exact hy

def horizontalFiber (G : Finset (ℤ × ℤ)) (y : ℤ) : Finset ℤ :=
  (G.filter (fun z => z.2 = y)).image Prod.fst

def goodVertex (p : ℕ) (θ : ℝ) (G : Finset (ℤ × ℤ)) (z : ℤ × ℤ) : Prop :=
  collisionFree p θ (G.image Prod.snd) z.2 ∧
    collisionFree p θ (horizontalFiber G z.2) z.1

def goodQuantizerSet (p : ℕ) (θ : ℝ) (G : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  G.filter (goodVertex p θ G)

def totalCollisionScore (p : ℕ) (θ : ℝ) (G : Finset (ℤ × ℤ)) : ℝ :=
  ∑ z ∈ G, (collisionScore p θ (G.image Prod.snd) z.2 +
    collisionScore p θ (horizontalFiber G z.2) z.1)

theorem totalCollisionScore_integrable (p : ℕ) (G : Finset (ℤ × ℤ)) :
    Integrable (fun θ => totalCollisionScore p θ G) thetaMeasure :=
  integrable_finsetSum G (fun z _ =>
    (collisionScore_integrable p (G.image Prod.snd) z.2).add
    (collisionScore_integrable p (horizontalFiber G z.2) z.1))

theorem totalCollisionScore_integral (p : ℕ) (G : Finset (ℤ × ℤ)) (κ : ℕ)
    (hκ : ∀ y ∈ G.image Prod.snd, (G.filter (fun z => z.2 = y)).card = κ)
    (hκN : κ ≤ (G.image Prod.snd).card) (hG : G.Nonempty)
    (hpN : 20*(G.image Prod.snd).card ≤ p) :
    ∫ θ, totalCollisionScore p θ G ∂thetaMeasure ≤ (G.card : ℝ)/5 := by
  have hN : 0 < (G.image Prod.snd).card := Finset.card_pos.mpr (hG.image _)
  have hp : 0 < p := by omega
  have hr : 4*((G.image Prod.snd).card : ℝ)/(p : ℝ) ≤ 1/5 := by
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hbound : 20*((G.image Prod.snd).card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpN
    apply (div_le_iff₀ hpR).mpr
    linarith
  unfold totalCollisionScore
  rw [integral_finsetSum G (f := fun z θ => collisionScore p θ (G.image Prod.snd) z.2 +
    collisionScore p θ (horizontalFiber G z.2) z.1)
    (fun z _ => (collisionScore_integrable p (G.image Prod.snd) z.2).add
      (collisionScore_integrable p (horizontalFiber G z.2) z.1))]
  calc
    _ ≤ ∑ _ ∈ G, 4*((G.image Prod.snd).card : ℝ)/(p : ℝ) := by
      apply Finset.sum_le_sum
      intro z hz
      rw [integral_add (collisionScore_integrable p _ _) (collisionScore_integrable p _ _)]
      have hY := collisionScore_integral p hp (G.image Prod.snd) z.2
      have hX := collisionScore_integral p hp (horizontalFiber G z.2) z.1
      have hxcard : (horizontalFiber G z.2).card ≤ κ := by
        calc
          _ ≤ (G.filter (fun u => u.2 = z.2)).card := Finset.card_image_le
          _ = κ := hκ z.2 (Finset.mem_image.mpr ⟨z,hz,rfl⟩)
      have hxN : ((horizontalFiber G z.2).card : ℝ) ≤ (G.image Prod.snd).card := by
        exact_mod_cast hxcard.trans hκN
      have hm := mul_le_mul_of_nonneg_right hxN (show (0 : ℝ) ≤ 2/(p : ℝ) by positivity)
      have he : 4*((G.image Prod.snd).card : ℝ)/(p : ℝ) =
          2*(((G.image Prod.snd).card : ℝ)*(2/(p : ℝ))) := by ring
      rw [he]
      linarith
    _ = (G.card : ℝ)*(4*((G.image Prod.snd).card : ℝ)/(p : ℝ)) := by simp
    _ ≤ (G.card : ℝ)*(1/5) := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
    _ = _ := by ring

theorem badVertex_le_score (p : ℕ) (θ : ℝ) (G : Finset (ℤ × ℤ)) (z : ℤ × ℤ) :
    (if goodVertex p θ G z then (0 : ℝ) else 1) ≤
      collisionScore p θ (G.image Prod.snd) z.2 +
        collisionScore p θ (horizontalFiber G z.2) z.1 := by
  have hY := collisionScore_ge_bad p θ (G.image Prod.snd) z.2
  have hX := collisionScore_ge_bad p θ (horizontalFiber G z.2) z.1
  have hYn := collisionScore_nonneg p θ (G.image Prod.snd) z.2
  have hXn := collisionScore_nonneg p θ (horizontalFiber G z.2) z.1
  unfold goodVertex
  split_ifs at * <;> simp_all <;> linarith

theorem goodQuantizerSet_dense_of_score (p : ℕ) (θ : ℝ) (G : Finset (ℤ × ℤ))
    (hscore : totalCollisionScore p θ G < (G.card : ℝ)/4) :
    3*G.card ≤ 4*(goodQuantizerSet p θ G).card := by
  have hc := Finset.card_filter_add_card_filter_not (s := G) (p := goodVertex p θ G)
  have hb : ((G.filter (fun z => ¬goodVertex p θ G z)).card : ℝ) ≤
      totalCollisionScore p θ G := by
    calc
      _ = ∑ z ∈ G, if goodVertex p θ G z then (0 : ℝ) else 1 := by
        rw [← Finset.sum_boole]
        congr 1
        ext z
        split_ifs <;> simp_all
      _ ≤ _ := Finset.sum_le_sum (fun z _ => badVertex_le_score p θ G z)
  have hcR : ((goodQuantizerSet p θ G).card : ℝ)+
      ((G.filter (fun z => ¬goodVertex p θ G z)).card : ℝ) = (G.card : ℝ) := by
    exact_mod_cast hc
  have he : 3*(G.card : ℝ) ≤ 4*((goodQuantizerSet p θ G).card : ℝ) := by linarith
  exact_mod_cast he

/-- A single choice of the circle parameter is simultaneously collision-free
on a dense set of vertices, including their vertical fiber alphabets. -/
theorem exists_dense_goodQuantizerSet (p : ℕ) (G : Finset (ℤ × ℤ)) (κ : ℕ)
    (hκ : ∀ y ∈ G.image Prod.snd, (G.filter (fun z => z.2 = y)).card = κ)
    (hκN : κ ≤ (G.image Prod.snd).card) (hG : G.Nonempty)
    (hpN : 20*(G.image Prod.snd).card ≤ p) :
    ∃ θ : ℝ, 3*G.card ≤ 4*(goodQuantizerSet p θ G).card := by
  have hmean := totalCollisionScore_integral p G κ hκ hκN hG hpN
  have hpos : (0 : ℝ) < G.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hG)
  have hex : ∃ θ, totalCollisionScore p θ G < (G.card : ℝ)/4 := by
    by_contra hn
    push Not at hn
    have he := integral_mono (μ := thetaMeasure)
      (integrable_const ((G.card : ℝ)/4)) (totalCollisionScore_integrable p G) hn
    simp only [integral_const,probReal_univ,one_smul] at he
    linarith
  obtain ⟨θ,hθ⟩ := hex
  exact ⟨θ,goodQuantizerSet_dense_of_score p θ G hθ⟩

end SumDifference.Homogenization
