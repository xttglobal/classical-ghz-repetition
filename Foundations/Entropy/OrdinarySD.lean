/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Entropy.ConditionalIdentities
import Foundations.Entropy.RationalPair

/-! Ordinary admissibility for every finite rational-valued joint law, as in
equation (1) and Section 2 of the companion paper *Lower bounds for sum–difference exponents*.
The least admissible constant `SD` is attained and lies between 1 and 2. -/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace Foundations.Entropy
open FiniteLaw

/-- The empty-input convention is zero; the SD interface itself requires two inputs. -/
def maxInputEntropy (R : Finset Slope) (p : FiniteLaw (ℚ × ℚ)) : ℝ :=
  if h : R.Nonempty then R.sup' h (projEntropy p) else 0

theorem projEntropy_le_max (R : Finset Slope) (p : FiniteLaw (ℚ × ℚ)) {r : Slope} (hr : r ∈ R) :
    projEntropy p r ≤ maxInputEntropy R p := by
  simp only [maxInputEntropy, dif_pos (show R.Nonempty from ⟨r,hr⟩)]
  exact le_sup' _ hr

theorem maxInputEntropy_le (R : Finset Slope) (p : FiniteLaw (ℚ × ℚ)) (hR : R.Nonempty)
    (b : ℝ) (h : ∀ r ∈ R, projEntropy p r ≤ b) : maxInputEntropy R p ≤ b := by
  simp only [maxInputEntropy, dif_pos hR]
  exact sup'_le _ _ h

theorem maxInputEntropy_nonneg (R : Finset Slope) (p : FiniteLaw (ℚ × ℚ)) :
    0 ≤ maxInputEntropy R p := by
  by_cases hR : R.Nonempty
  · obtain ⟨r,hr⟩ := hR
    exact (entropy_nonneg _).trans (projEntropy_le_max R p hr)
  · simp [maxInputEntropy, hR]

/-- Every finite law is quantified; nonnegativity of the coefficient is a theorem. -/
def OrdinaryAdmissible (R : Finset Slope) (s : Slope) (b : ℝ) : Prop :=
  ∀ p : FiniteLaw (ℚ × ℚ), projEntropy p s ≤ b * maxInputEntropy R p

def ValidSlopeSystem (R : Finset Slope) (s : Slope) : Prop := 2 ≤ R.card ∧ s ∉ R

/-- Distinct projective slope rows determine both rational coordinates. -/
theorem projection_pair_injective (r t : Slope) (hrt : r ≠ t) :
    Function.Injective (fun z : ℚ × ℚ => (projection r z, projection t z)) := by
  intro z w he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  induction r using WithTop.recTopCoe with
  | top =>
    induction t using WithTop.recTopCoe with
    | top => exact (hrt rfl).elim
    | coe t =>
      simp only [projection] at h1 h2
      rw [h1] at h2
      exact Prod.ext (add_right_cancel h2) h1
  | coe r =>
    induction t using WithTop.recTopCoe with
    | top =>
      simp only [projection] at h1 h2
      rw [h2] at h1
      exact Prod.ext (add_right_cancel h1) h2
    | coe t =>
      have hn : r - t ≠ 0 := sub_ne_zero.mpr (fun h => hrt (congrArg WithTop.some h))
      simp only [projection] at h1 h2
      have hmul : (r-t) * z.2 = (r-t) * w.2 := by nlinarith
      have hy := mul_left_cancel₀ hn hmul
      rw [hy] at h1
      exact Prod.ext (add_right_cancel h1) hy

theorem entropy_le_two_max (R : Finset Slope) (hR : 2 ≤ R.card) (p : FiniteLaw (ℚ × ℚ)) :
    entropy p ≤ 2 * maxInputEntropy R p := by
  obtain ⟨r,hr,t,ht,hrt⟩ := one_lt_card.mp hR
  have h := joint_subadditive (map (fun z => (projection r z, projection t z)) p)
  rw [entropy_map_of_injective _ _ (projection_pair_injective r t hrt)] at h
  have hfst : fst (map (fun z => (projection r z, projection t z)) p) = map (projection r) p := by
    simp [fst, Function.comp_def]
  have hsnd : snd (map (fun z => (projection r z, projection t z)) p) = map (projection t) p := by
    simp [snd, Function.comp_def]
  rw [hfst, hsnd] at h
  have hr' := projEntropy_le_max R p hr
  have ht' := projEntropy_le_max R p ht
  change entropy (map (projection r) p) ≤ _ at hr'
  change entropy (map (projection t) p) ≤ _ at ht'
  linarith

theorem two_ordinaryAdmissible (R : Finset Slope) (s : Slope) (hR : 2 ≤ R.card) :
    OrdinaryAdmissible R s 2 := fun p =>
  (entropy_map_le (projection s) p).trans (entropy_le_two_max R hR p)

/-- The horizontal and vertical fair laws have rational-valued atoms. -/
def axisLaw (vertical : Bool) : FiniteLaw (ℚ × ℚ) :=
  map (fun x : ℚ => if vertical then (0,x) else (x,0))
    (uniform ({0,1} : Finset ℚ) (by simp))

theorem entropy_axisLaw (v : Bool) : entropy (axisLaw v) = Real.log 2 := by
  unfold axisLaw
  rw [entropy_map_of_injective]
  · simp
  · cases v <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact fun _ _ h => congrArg Prod.fst h
    · exact fun _ _ h => congrArg Prod.snd h

theorem projEntropy_axis_horizontal (r : ℚ) : projEntropy (axisLaw false) (r : Slope) = Real.log 2 := by
  simp only [projEntropy, axisLaw, map_comp, Function.comp_def, projection,
    Bool.false_eq_true, if_false, if_true, mul_zero, add_zero]
  rw [entropy_map_of_injective (fun x : ℚ => x) _ (fun _ _ h => h)]
  simp

theorem projEntropy_axis_horizontal_top : projEntropy (axisLaw false) ⊤ = 0 := by
  simp [projEntropy, axisLaw, projection, Function.comp_def]

theorem projEntropy_axis_vertical_top : projEntropy (axisLaw true) ⊤ = Real.log 2 := by
  simp only [projEntropy, axisLaw, map_comp, Function.comp_def, projection,
    Bool.false_eq_true, if_false, if_true, mul_zero, add_zero]
  rw [entropy_map_of_injective (fun x : ℚ => x) _ (fun _ _ h => h)]
  simp

theorem projEntropy_axis_vertical (r : ℚ) (hr : r ≠ 0) :
    projEntropy (axisLaw true) (r : Slope) = Real.log 2 := by
  simp only [projEntropy, axisLaw, map_comp, Function.comp_def, projection, if_true, zero_add]
  rw [entropy_scale _ r hr]
  simp

theorem maxInputEntropy_axis (R : Finset Slope) (hR : 2 ≤ R.card) (v : Bool) :
    maxInputEntropy R (axisLaw v) = Real.log 2 := by
  have hn : R.Nonempty := card_pos.mp (by omega)
  apply le_antisymm
  · apply maxInputEntropy_le R _ hn
    intro r hr
    exact (entropy_map_le _ _).trans_eq (entropy_axisLaw v)
  · cases v
    · obtain ⟨r,hr,htop⟩ := exists_mem_ne hR (⊤ : Slope)
      obtain ⟨q,rfl⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← projEntropy_axis_horizontal q]
      exact projEntropy_le_max R _ hr
    · obtain ⟨r,hr,hzero⟩ := exists_mem_ne hR ((0 : ℚ) : Slope)
      induction r using WithTop.recTopCoe with
      | top => rw [← projEntropy_axis_vertical_top]; exact projEntropy_le_max R _ hr
      | coe r =>
        have hn : r ≠ 0 := fun h => hzero (congrArg WithTop.some h)
        rw [← projEntropy_axis_vertical r hn]
        exact projEntropy_le_max R _ hr

theorem ordinaryAdmissible_ge_one (R : Finset Slope) (s : Slope) (hR : 2 ≤ R.card)
    (b : ℝ) (hb : OrdinaryAdmissible R s b) : 1 ≤ b := by
  have hp : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  induction s using WithTop.recTopCoe with
  | top =>
    have h := hb (axisLaw true)
    rw [projEntropy_axis_vertical_top, maxInputEntropy_axis R hR true] at h
    nlinarith
  | coe s =>
    have h := hb (axisLaw false)
    rw [projEntropy_axis_horizontal, maxInputEntropy_axis R hR false] at h
    nlinarith

theorem ordinaryAdmissible_mono {R : Finset Slope} {s : Slope} {a b : ℝ}
    (ha : OrdinaryAdmissible R s a) (hab : a ≤ b) : OrdinaryAdmissible R s b := by
  intro p
  exact (ha p).trans (mul_le_mul_of_nonneg_right hab (maxInputEntropy_nonneg R p))

theorem ordinaryAdmissible_nonempty (R : Finset Slope) (s : Slope) (hR : 2 ≤ R.card) :
    {b : ℝ | OrdinaryAdmissible R s b}.Nonempty := ⟨2,two_ordinaryAdmissible R s hR⟩

theorem ordinaryAdmissible_bddBelow (R : Finset Slope) (s : Slope) (hR : 2 ≤ R.card) :
    BddBelow {b : ℝ | OrdinaryAdmissible R s b} := ⟨1, fun b hb => ordinaryAdmissible_ge_one R s hR b hb⟩

/-- The ordinary exponent is defined only for valid slope systems, after nonemptiness and boundedness. -/
def SD (R : Finset Slope) (s : Slope) (_h : ValidSlopeSystem R s) : ℝ :=
  sInf {b : ℝ | OrdinaryAdmissible R s b}

theorem one_le_SD (R : Finset Slope) (s : Slope) (h : ValidSlopeSystem R s) : 1 ≤ SD R s h :=
  le_csInf (ordinaryAdmissible_nonempty R s h.1) (fun b hb => ordinaryAdmissible_ge_one R s h.1 b hb)

theorem SD_le_two (R : Finset Slope) (s : Slope) (h : ValidSlopeSystem R s) : SD R s h ≤ 2 :=
  csInf_le (ordinaryAdmissible_bddBelow R s h.1) (two_ordinaryAdmissible R s h.1)

/-- Zero maximum forces zero output, with no division by that maximum. -/
theorem projEntropy_eq_zero_of_max_zero (R : Finset Slope) (s : Slope) (hR : 2 ≤ R.card)
    (p : FiniteLaw (ℚ × ℚ)) (hp : maxInputEntropy R p = 0) : projEntropy p s = 0 := by
  have h := two_ordinaryAdmissible R s hR p
  rw [hp, mul_zero] at h
  exact le_antisymm h (entropy_nonneg _)

theorem SD_ordinaryAdmissible (R : Finset Slope) (s : Slope) (h : ValidSlopeSystem R s) :
    OrdinaryAdmissible R s (SD R s h) := by
  intro p
  by_cases hp : maxInputEntropy R p = 0
  · rw [hp, mul_zero, projEntropy_eq_zero_of_max_zero R s h.1 p hp]
  · have hpos := lt_of_le_of_ne (maxInputEntropy_nonneg R p) (Ne.symm hp)
    have hb : projEntropy p s / maxInputEntropy R p ≤ SD R s h := by
      apply le_csInf (ordinaryAdmissible_nonempty R s h.1)
      intro b hb
      exact (div_le_iff₀ hpos).mpr (hb p)
    exact (div_le_iff₀ hpos).mp hb

theorem ordinaryAdmissible_iff_SD_le (R : Finset Slope) (s : Slope) (h : ValidSlopeSystem R s) (b : ℝ) :
    OrdinaryAdmissible R s b ↔ SD R s h ≤ b := by
  constructor
  · exact csInf_le (ordinaryAdmissible_bddBelow R s h.1)
  · exact ordinaryAdmissible_mono (SD_ordinaryAdmissible R s h)

end Foundations.Entropy
