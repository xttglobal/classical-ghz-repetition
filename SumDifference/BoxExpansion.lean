/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.ProgressionExpansion
import SumDifference.BoxCounting
import SumDifference.BoxGeometry

noncomputable section
open scoped BigOperators Classical Pointwise
namespace SumDifference.Homogenization

def normalizedFiber {K : Type*} [Field K] [DecidableEq K]
    (H : Finset (K × K)) (y : K) : Finset K :=
  (H.filter (fun z => z.2 = y)).image (fun z => -z.1/y)

theorem expanded_fiber_rectangle_hit {K : Type*} [Field K] [DecidableEq K]
    (H : Finset (K × K)) (I J : Finset K) (y j s : K)
    (hy : y ≠ 0) (hj : j ≠ 0) (hjJ : j ∈ J)
    (hs : s ∈ normalizedFiber H y + I.image (fun i => j⁻¹*i)) :
    y ∈ (rectanglePoints H I J (y/j) ((-y)*s)).image Prod.snd := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.mem_add.mp hs
  obtain ⟨z,hz,hza⟩ := Finset.mem_image.mp ha
  obtain ⟨hzH,hzy⟩ := Finset.mem_filter.mp hz
  obtain ⟨i,hi,hib⟩ := Finset.mem_image.mp hb
  apply Finset.mem_image.mpr
  refine ⟨z,Finset.mem_filter.mpr ⟨hzH,?_,?_⟩,hzy⟩
  · apply Finset.mem_image.mpr
    refine ⟨i,hi,?_⟩
    rw [← hab,← hza,← hib]
    field_simp
    <;> ring
  · apply Finset.mem_image.mpr
    refine ⟨j,hjJ,?_⟩
    rw [hzy]
    exact div_mul_cancel₀ y hj

theorem rectangle_hit_pairs_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {ι : Type*} [DecidableEq ι]
    (H : Finset (K × K)) (I J : Finset K) (y : K) (hy : y ≠ 0)
    (good : Finset ι) (index : ι → K) (S : ι → Finset K)
    (hinj : Set.InjOn index (good : Set ι))
    (hindex : ∀ j ∈ good, index j ∈ J ∧ index j ≠ 0)
    (hS : ∀ j ∈ good, S j ⊆ normalizedFiber H y + I.image (fun i => (index j)⁻¹*i)) :
    ∑ j ∈ good, (S j).card ≤
      ((Finset.univ : Finset (K × K)).filter (fun z =>
        y ∈ (rectanglePoints H I J z.1 z.2).image Prod.snd)).card := by
  let src := good.sigma S
  let f : (Σ _ : ι, K) → K × K := fun z => (y/index z.1,(-y)*z.2)
  have hf : Set.InjOn f (src : Set (Σ _ : ι,K)) := by
    intro u hu v hv he
    have h := @anchored_pair_injective K _ y hy
      (index u.1,u.2) (index v.1,v.2) he
    obtain ⟨hu1,hu2⟩ := Finset.mem_sigma.mp hu
    obtain ⟨hv1,hv2⟩ := Finset.mem_sigma.mp hv
    exact Sigma.ext (hinj hu1 hv1 (congrArg Prod.fst h))
      (heq_of_eq (congrArg Prod.snd h))
  have hsub : src.image f ⊆
      ((Finset.univ : Finset (K × K)).filter (fun z =>
        y ∈ (rectanglePoints H I J z.1 z.2).image Prod.snd)) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hu1,hu2⟩ := Finset.mem_sigma.mp hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    exact expanded_fiber_rectangle_hit H I J y (index u.1) u.2 hy
      (hindex u.1 hu1).2 (hindex u.1 hu1).1 (hS u.1 hu1 hu2)
  calc
    _ = src.card := (Finset.card_sigma good S).symm
    _ = (src.image f).card := (Finset.card_image_iff.mpr hf).symm
    _ ≤ _ := Finset.card_le_card hsub

theorem normalizedFiber_card {K : Type*} [Field K] [DecidableEq K]
    (H : Finset (K × K)) (y : K) (hy : y ≠ 0) :
    (normalizedFiber H y).card = (H.filter (fun z => z.2 = y)).card := by
  apply Finset.card_image_iff.mpr
  intro u hu v hv he
  apply Prod.ext
  · have he' := congrArg (fun t : K => t*y) he
    simp only [div_mul_cancel₀ _ hy] at he'
    exact neg_injective he'
  · exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm

theorem short_index_injective {p m : ℕ} [Fact p.Prime] (hm : m < p) :
    Set.InjOn (fun j : ℕ => (j : ZMod p)) (Finset.Icc 1 m : Set ℕ) := by
  intro j hj k hk he
  have hjp : j < p := (Finset.mem_Icc.mp hj).2.trans_lt hm
  have hkp : k < p := (Finset.mem_Icc.mp hk).2.trans_lt hm
  have h := congrArg ZMod.val he
  simpa only [ZMod.val_natCast_of_lt hjp,ZMod.val_natCast_of_lt hkp] using h

theorem short_index_ne_zero {p m : ℕ} [Fact p.Prime] (hm : m < p)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : (j : ZMod p) ≠ 0 := by
  intro he
  have hjp : j < p := (Finset.mem_Icc.mp hj).2.trans_lt hm
  have h := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hjp,ZMod.val_zero] at h
  have := (Finset.mem_Icc.mp hj).1
  omega

theorem inverseInterval_image {p m : ℕ} [Fact p.Prime] (hm : m < p)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 m) :
    inverseDilate (shortMultiplierUnit (p := p) j) (initialInterval m) =
      (initialInterval m).image (fun i => (j : ZMod p)⁻¹*i) := by
  unfold inverseDilate
  congr 1
  funext i
  rw [Units.val_inv_eq_inv_val,shortMultiplierUnit_val m j hm hj]

theorem progression_fiber_hit_pairs (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p → ∀ m : ℕ, 0 < m → m < p →
      ∀ (H : Finset (ZMod p × ZMod p)) (y : ZMod p), y ≠ 0 →
      p ≤ (H.filter (fun z => z.2 = y)).card*m →
      (m : ℝ)/2*(p : ℝ)^(1-δ) ≤
        (((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun z =>
          y ∈ (rectanglePoints H (initialInterval m) (positiveInterval p m)
            z.1 z.2).image Prod.snd)).card : ℝ) := by
  obtain ⟨P,hP⟩ := progression_expansion_power δ hδ hδ1
  refine ⟨P,?_⟩
  intro p hp hPp m hm hmp H y hy hmass
  let A := normalizedFiber H y
  let S : ℕ → Finset (ZMod p) := fun j =>
    A+inverseDilate (shortMultiplierUnit j) (initialInterval m)
  let good := (Finset.Icc 1 m).filter (fun j => (p : ℝ)^(1-δ) ≤ ((S j).card : ℝ))
  have hhalf : m ≤ 2*good.card := by
    apply hP p hPp m hm hmp A
    simpa only [A,normalizedFiber_card H y hy] using hmass
  have hcount := rectangle_hit_pairs_card H (initialInterval m) (positiveInterval p m) y hy
    good (fun j : ℕ => (j : ZMod p)) S
    ((short_index_injective hmp).mono (by intro j hj; exact (Finset.mem_filter.mp hj).1))
    (by
      intro j hj
      have hjrange := (Finset.mem_filter.mp hj).1
      constructor
      · simp only [positiveInterval,Finset.mem_image]
        exact ⟨j,hjrange,rfl⟩
      · exact short_index_ne_zero hmp j hjrange)
    (by
      intro j hj
      have hjrange := (Finset.mem_filter.mp hj).1
      dsimp only [S,A]
      rw [inverseInterval_image hmp j hjrange])
  have hhalfR : (m : ℝ) ≤ 2*(good.card : ℝ) := by exact_mod_cast hhalf
  have hlower : (good.card : ℝ)*(p : ℝ)^(1-δ) ≤
      ∑ j ∈ good, ((S j).card : ℝ) := by
    calc
      _ = ∑ j ∈ good, (p : ℝ)^(1-δ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
  have hcountR : (∑ j ∈ good, ((S j).card : ℝ)) ≤
      (((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun z =>
          y ∈ (rectanglePoints H (initialInterval m) (positiveInterval p m)
            z.1 z.2).image Prod.snd)).card : ℝ) := by exact_mod_cast hcount
  apply le_trans _ (hlower.trans hcountR)
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem rectangle_vertical_subset_original {K : Type*} [Field K] [DecidableEq K]
    (H : Finset (K × K)) (I J : Finset K) (d t : K) :
    (rectanglePoints H I J d t).image Prod.snd ⊆ H.image Prod.snd := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨z,(Finset.mem_filter.mp hz).1,rfl⟩

theorem rectangle_vertical_double_count {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (H : Finset (K × K)) (I J : Finset K) :
    ∑ z : K × K, ((rectanglePoints H I J z.1 z.2).image Prod.snd).card =
      ∑ y ∈ H.image Prod.snd, ((Finset.univ : Finset (K × K)).filter (fun z =>
        y ∈ (rectanglePoints H I J z.1 z.2).image Prod.snd)).card := by
  have h := sum_filter_card_switch (Finset.univ : Finset (K × K))
    (H.image Prod.snd) (fun z y => y ∈ (rectanglePoints H I J z.1 z.2).image Prod.snd)
  convert h using 1
  · apply Finset.sum_congr rfl
    intro z hz
    congr 1
    ext y
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · intro h
      refine ⟨?_,h⟩
      obtain ⟨q,hq,hqy⟩ := h
      exact ⟨q,(Finset.mem_filter.mp hq).1,hqy⟩
    · exact And.right
  · apply Finset.sum_congr rfl
    intro y hy
    congr 1
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]

theorem progression_box_output_total (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p → ∀ m : ℕ, 0 < m → m < p →
      ∀ H : Finset (ZMod p × ZMod p),
      (∀ y ∈ (H.image Prod.snd).erase 0,
        p ≤ (H.filter (fun z => z.2 = y)).card*m) →
      (((H.image Prod.snd).erase 0).card : ℝ)*((m : ℝ)/2)*(p : ℝ)^(1-δ) ≤
        ∑ z : ZMod p × ZMod p,
          (((rectanglePoints H (initialInterval m) (positiveInterval p m)
            z.1 z.2).image Prod.snd).card : ℝ) := by
  obtain ⟨P,hP⟩ := progression_fiber_hit_pairs δ hδ hδ1
  refine ⟨P,?_⟩
  intro p hp hPp m hm hmp H hmass
  let Y := H.image Prod.snd
  let hits : ZMod p → ℕ := fun y =>
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun z =>
      y ∈ (rectanglePoints H (initialInterval m) (positiveInterval p m)
        z.1 z.2).image Prod.snd)).card
  have hsum : (((Y.erase 0).card : ℝ)*((m : ℝ)/2)*(p : ℝ)^(1-δ)) ≤
      ∑ y ∈ Y.erase 0, (hits y : ℝ) := by
    calc
      _ = ∑ y ∈ Y.erase 0, ((m : ℝ)/2)*(p : ℝ)^(1-δ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun y hy =>
        hP p hPp m hm hmp H y (Finset.mem_erase.mp hy).1 (hmass y hy))
  have hmono : ∑ y ∈ Y.erase 0, (hits y : ℝ) ≤ ∑ y ∈ Y, (hits y : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 Y)
      (fun y _ _ => Nat.cast_nonneg _)
  apply hsum.trans (hmono.trans_eq _)
  have hid := rectangle_vertical_double_count H (initialInterval m) (positiveInterval p m)
  exact_mod_cast hid.symm

theorem erase_zero_card_lower {K : Type*} [Zero K] [DecidableEq K]
    (Y : Finset K) (p : ℕ) (hp : 320 ≤ p) (hY : p ≤ 160*Y.card) :
    (p : ℝ)/320 ≤ ((Y.erase 0).card : ℝ) := by
  have hc : Y.card ≤ (Y.erase 0).card+1 := by
    have h := Finset.pred_card_le_card_erase (s := Y) (a := (0 : K))
    omega
  have hR : (Y.card : ℝ) ≤ ((Y.erase 0).card : ℝ)+1 := by exact_mod_cast hc
  have hpR : (320 : ℝ) ≤ p := by exact_mod_cast hp
  have hYR : (p : ℝ) ≤ 160*(Y.card : ℝ) := by exact_mod_cast hY
  linarith

theorem progression_box_output_mean (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p → 320 ≤ p →
      ∀ m : ℕ, 0 < m → m < p → ∀ H : Finset (ZMod p × ZMod p),
      p ≤ 160*(H.image Prod.snd).card →
      (∀ y ∈ (H.image Prod.snd).erase 0,
        p ≤ (H.filter (fun z => z.2 = y)).card*m) →
      ((Fintype.card (ZMod p × ZMod p) : ℕ) : ℝ)*
        ((m : ℝ)/(640*(p : ℝ)^δ)) ≤
        ∑ z : ZMod p × ZMod p,
          (((rectanglePoints H (initialInterval m) (positiveInterval p m)
            z.1 z.2).image Prod.snd).card : ℝ) := by
  obtain ⟨P,hP⟩ := progression_box_output_total δ hδ hδ1
  refine ⟨P,?_⟩
  intro p hp hPp hp320 m hm hmp H hY hmass
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hE := erase_zero_card_lower (H.image Prod.snd) p hp320 hY
  apply le_trans _ (hP p hPp m hm hmp H hmass)
  calc
    _ = ((p : ℝ)/320)*((m : ℝ)/2)*(p : ℝ)^(1-δ) := by
      simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul]
      rw [Real.rpow_sub hpR,Real.rpow_one]
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hE (by positivity))
      (Real.rpow_nonneg hpR.le _)

end SumDifference.Homogenization
