/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.GHZBallSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Slicing the successful region for two uniform points of a Euclidean ball. -/

namespace SumDifference.GHZBallGeometry

open Set Metric MeasureTheory MeasureTheory.Measure Module
open scoped ENNReal Real Pointwise

noncomputable section

private theorem volume_unitBall_ne_top (n : ℕ) : volume (unitBall n) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

private def primary (n : ℕ) : Set (Space n × Space n) :=
  {z | ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ ‖z.1‖ ∧ ‖z.1 + z.2‖ ≤ ‖z.1‖}

private theorem measurable_primary (n : ℕ) : MeasurableSet (primary n) := by
  change MeasurableSet ({z : Space n × Space n | ‖z.1‖ ≤ 1} ∩
    ({z : Space n × Space n | ‖z.2‖ ≤ ‖z.1‖} ∩
      {z : Space n × Space n | ‖z.1 + z.2‖ ≤ ‖z.1‖}))
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop)))

private theorem volume_norm_tie (n : ℕ) :
    volume {z : Space (n + 1) × Space (n + 1) | ‖z.1‖ = ‖z.2‖} = 0 := by
  change (volume.prod volume) _ = 0
  rw [measure_prod_null (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  filter_upwards [] with x
  change volume {y : Space (n + 1) | ‖x‖ = ‖y‖} = 0
  simpa [sphere, dist_zero_right, eq_comm] using
    (addHaar_sphere (volume : Measure (Space (n + 1))) 0 ‖x‖)

private def rotate (n : ℕ) (z : Space n × Space n) : Space n × Space n :=
  (z.1 + z.2, -z.1)

private theorem rotate_preserving (n : ℕ) : MeasurePreserving (rotate n) := by
  change MeasurePreserving (rotate n) (volume.prod volume) (volume.prod volume)
  have h : (fun z : Space n × Space n => (z.2 + z.1, -z.1)) = rotate n := by
    funext z
    simp [rotate, add_comm]
  rw [← h]
  exact measurePreserving_add_prod_neg volume volume

private theorem triple_volume (n : ℕ) :
    volume (successRegion (n + 1)) = 3 * volume (primary (n + 1)) := by
  let d := n + 1
  let A := primary d
  let B := Prod.swap ⁻¹' A
  let C := rotate d ⁻¹' A
  have hA : MeasurableSet A := measurable_primary d
  have hB : MeasurableSet B := hA.preimage measurable_swap
  have hC : MeasurableSet C := hA.preimage (rotate_preserving d).measurable
  have hvolB : volume B = volume A :=
    measurePreserving_swap.measure_preimage hA.nullMeasurableSet
  have hvolC : volume C = volume A :=
    (rotate_preserving d).measure_preimage hA.nullMeasurableSet
  have memA (z : Space d × Space d) :
      z ∈ A ↔ ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ ‖z.1‖ ∧ ‖z.1 + z.2‖ ≤ ‖z.1‖ := Iff.rfl
  have memB (z : Space d × Space d) :
      z ∈ B ↔ ‖z.2‖ ≤ 1 ∧ ‖z.1‖ ≤ ‖z.2‖ ∧ ‖z.1 + z.2‖ ≤ ‖z.2‖ := by
    change Prod.swap z ∈ A ↔ _
    rw [memA]
    simp [add_comm]
  have memC (z : Space d × Space d) :
      z ∈ C ↔ ‖z.1 + z.2‖ ≤ 1 ∧ ‖z.1‖ ≤ ‖z.1 + z.2‖ ∧ ‖z.2‖ ≤ ‖z.1 + z.2‖ := by
    change rotate d z ∈ A ↔ _
    rw [memA]
    simp [rotate]
  have tieAB : volume (A ∩ B) = 0 := by
    refine eq_bot_mono (measure_mono ?_) (volume_norm_tie n)
    intro z hz
    exact le_antisymm ((memB z).mp hz.2).2.1 ((memA z).mp hz.1).2.1
  let tie : Set (Space d × Space d) := {z | ‖z.1‖ = ‖z.2‖}
  have hTie : MeasurableSet tie := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have tieAC : volume (A ∩ C) = 0 := by
    refine eq_bot_mono (measure_mono (t := rotate d ⁻¹' tie) ?_) ?_
    · intro z hz
      change ‖z.1 + z.2‖ = ‖-z.1‖
      rw [norm_neg]
      exact le_antisymm ((memA z).mp hz.1).2.2 ((memC z).mp hz.2).2.1
    · rw [(rotate_preserving d).measure_preimage hTie.nullMeasurableSet]
      exact volume_norm_tie n
  have tieBC : volume (B ∩ C) = 0 := by
    refine eq_bot_mono (measure_mono (t := Prod.swap ⁻¹' (rotate d ⁻¹' tie)) ?_) ?_
    · intro z hz
      change ‖z.2 + z.1‖ = ‖-z.2‖
      rw [norm_neg, add_comm]
      exact le_antisymm ((memB z).mp hz.1).2.2 ((memC z).mp hz.2).2.2
    · calc
        _ = volume (rotate d ⁻¹' tie) :=
          measurePreserving_swap.measure_preimage
            (hTie.preimage (rotate_preserving d).measurable).nullMeasurableSet
        _ = volume tie := (rotate_preserving d).measure_preimage hTie.nullMeasurableSet
        _ = ⊥ := volume_norm_tie n
  have hUnion : successRegion d = (A ∪ B) ∪ C := by
    ext z
    simp only [successRegion, mem_setOf_eq, mem_union, memA, memB, memC]
    constructor
    · intro hz
      by_cases h : ‖z.1‖ ≤ ‖z.2‖
      · by_cases h' : ‖z.2‖ ≤ ‖z.1 + z.2‖
        · exact Or.inr ⟨hz.2.2, h.trans h', h'⟩
        · exact Or.inl (Or.inr ⟨hz.2.1, h, le_of_not_ge h'⟩)
      · by_cases h' : ‖z.1‖ ≤ ‖z.1 + z.2‖
        · exact Or.inr ⟨hz.2.2, h', (le_of_not_ge h).trans h'⟩
        · exact Or.inl (Or.inl ⟨hz.1, le_of_not_ge h, le_of_not_ge h'⟩)
    · rintro ((h | h) | h)
      · exact ⟨h.1, h.2.1.trans h.1, h.2.2.trans h.1⟩
      · exact ⟨h.2.1.trans h.1, h.1, h.2.2.trans h.1⟩
      · exact ⟨h.2.1.trans h.1, h.2.2.trans h.1, h.1⟩
  have tieUnion : volume ((A ∪ B) ∩ C) = 0 := by
    rw [union_inter_distrib_right]
    exact measure_union_null tieAC tieBC
  rw [hUnion, measure_union₀ hC.nullMeasurableSet tieUnion,
    measure_union₀ hB.nullMeasurableSet tieAB, hvolB, hvolC]
  rw [← two_mul, ← add_one_mul]
  congr 1
  norm_num

private theorem volume_half_ball_pair (n : ℕ) :
    (∫⁻ x in unitBall (n + 1),
        volume (closedBall (0 : Space (n + 1)) ‖x‖)) * 2 =
      (volume (unitBall (n + 1))) ^ 2 := by
  let E := Space (n + 1)
  let A : Set (E × E) := {z | ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ ‖z.1‖}
  have hA : MeasurableSet A :=
    (measurableSet_le (by fun_prop : Measurable fun z : E × E => ‖z.1‖)
      measurable_const).inter (measurableSet_le (by fun_prop : Measurable fun z : E × E => ‖z.2‖)
        (by fun_prop))
  let B := Prod.swap ⁻¹' A
  have hB : MeasurableSet B := hA.preimage measurable_swap
  have hvolB : volume B = volume A :=
    measurePreserving_swap.measure_preimage hA.nullMeasurableSet
  have hUnion : A ∪ B = unitBall (n + 1) ×ˢ unitBall (n + 1) := by
    ext z
    change (‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ ‖z.1‖) ∨ (‖z.2‖ ≤ 1 ∧ ‖z.1‖ ≤ ‖z.2‖) ↔ _
    simp only [unitBall, mem_prod, mem_closedBall, dist_zero_right]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans h.1⟩
      · exact ⟨h.2.trans h.1, h.1⟩
    · exact fun h => (le_total ‖z.2‖ ‖z.1‖).elim (fun hz => Or.inl ⟨h.1, hz⟩)
        (fun hz => Or.inr ⟨h.2, hz⟩)
  have hInter : volume (A ∩ B) = 0 := by
    refine eq_bot_mono (measure_mono ?_) (volume_norm_tie n)
    intro z hz
    exact le_antisymm hz.2.2 hz.1.2
  have hsection (x : E) : volume (Prod.mk x ⁻¹' A) =
      (unitBall (n + 1)).indicator
        (fun t => volume (closedBall (0 : E) ‖t‖)) x := by
    by_cases hx : ‖x‖ ≤ 1
    · have hx' : x ∈ unitBall (n + 1) := by simpa [unitBall, mem_closedBall] using hx
      rw [indicator_of_mem hx']
      congr 1
      ext y
      simp [A, hx, mem_closedBall]
    · have hx' : x ∉ unitBall (n + 1) := by simpa [unitBall, mem_closedBall] using hx
      rw [indicator_of_notMem hx']
      have : Prod.mk x ⁻¹' A = ∅ := by ext y; simp [A, hx]
      simp [this]
  have hvolA : volume A = ∫⁻ x in unitBall (n + 1),
      volume (closedBall (0 : E) ‖x‖) := by
    change (volume.prod volume) _ = _
    rw [prod_apply hA]
    simp_rw [hsection]
    rw [lintegral_indicator (measurableSet_unitBall _)]
  rw [← hvolA, mul_two]
  calc
    volume A + volume A = volume A + volume B := by rw [hvolB]
    _ = volume (A ∪ B) := (measure_union₀ hB.nullMeasurableSet hInter).symm
    _ = _ := by
      rw [hUnion, pow_two]
      exact prod_prod _ _

theorem unitVolume_zero : unitVolume 0 = 1 := by
  simp [unitVolume, volume_euclideanSpace_eq_dirac,
    unitBall, mem_closedBall]

/-- The area profile of the unit ball in dimension `n + 1`. -/
def profile (n : ℕ) (t : ℝ) : ℝ := (1 - t ^ 2) ^ ((n : ℝ) / 2)

theorem continuous_profile (n : ℕ) : Continuous (profile n) :=
  (Real.continuous_rpow_const (by positivity)).comp (by fun_prop)

private theorem volume_slice (n : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    volume (closedBall (0 : Space n) (Real.sqrt (1 - t ^ 2))) =
      ENNReal.ofReal (profile n t) * volume (unitBall n) := by
  rw [addHaar_closedBall' volume _ (Real.sqrt_nonneg _)]
  simp only [finrank_euclideanSpace_fin, unitBall]
  congr 1
  unfold profile
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast]
  · congr 1
    ring_nf
  · have ht' : |t| ≤ 1 := abs_le.mpr ht
    nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht'), sq_abs t]

private def sliceCap (n : ℕ) (a : ℝ) : Set (ℝ × Space n) :=
  {z | a ≤ z.1 ∧ z.1 ^ 2 + ‖z.2‖ ^ 2 ≤ 1}

private theorem measurable_sliceCap (n : ℕ) (a : ℝ) : MeasurableSet (sliceCap n a) := by
  change MeasurableSet ({z : ℝ × Space n | a ≤ z.1} ∩
    {z : ℝ × Space n | z.1 ^ 2 + ‖z.2‖ ^ 2 ≤ 1})
  exact (measurableSet_le measurable_const (by fun_prop)).inter
    (measurableSet_le (by fun_prop) measurable_const)

private theorem volume_sliceCap (n : ℕ) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    volume (sliceCap n a) =
      ENNReal.ofReal (∫ t in a..1, profile n t) * volume (unitBall n) := by
  have section_eq (t : ℝ) : volume (Prod.mk t ⁻¹' sliceCap n a) =
      (Icc a 1).indicator
        (fun t => ENNReal.ofReal (profile n t) * volume (unitBall n)) t := by
    by_cases ht : t ∈ Icc a 1
    · rw [indicator_of_mem ht, ← volume_slice n ⟨ha.1.trans ht.1, ht.2⟩]
      congr 1
      have ht' : |t| ≤ 1 := abs_le.mpr ⟨ha.1.trans ht.1, ht.2⟩
      have hnonneg : 0 ≤ 1 - t ^ 2 := by
        nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht'), sq_abs t]
      ext y
      change (a ≤ t ∧ t ^ 2 + ‖y‖ ^ 2 ≤ 1) ↔ y ∈ closedBall 0 _
      rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg y) (Real.sqrt_nonneg _),
        Real.sq_sqrt hnonneg]
      rw [and_iff_right ht.1]
      constructor <;> intro h <;> linarith
    · rw [indicator_of_notMem ht]
      have hEmpty : Prod.mk t ⁻¹' sliceCap n a = ∅ := by
        ext y
        simp only [mem_preimage, sliceCap, mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro hy
        apply ht
        refine ⟨hy.1, ?_⟩
        by_contra! h
        nlinarith [sq_nonneg ‖y‖, mul_pos (sub_pos.mpr h) (by linarith : 0 < t + 1)]
      simp [hEmpty]
  change (volume.prod volume) _ = _
  rw [prod_apply (measurable_sliceCap _ _)]
  simp_rw [section_eq]
  rw [lintegral_indicator measurableSet_Icc, lintegral_mul_const' _ _ (volume_unitBall_ne_top _)]
  congr 1
  rw [intervalIntegral.integral_of_le ha.2, ← integral_Icc_eq_integral_Ioc]
  refine ofReal_integral_eq_lintegral_ofReal ((continuous_profile n).continuousOn.integrableOn_compact
    isCompact_Icc) ?_ |>.symm
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  apply Real.rpow_nonneg _ _
  have ht' : |t| ≤ 1 := abs_le.mpr ⟨ha.1.trans ht.1, ht.2⟩
  nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht'), sq_abs t]

private abbrev SlicedSpace (n : ℕ) := WithLp 2 (ℝ × Space n)

private def sliceIsometry (n : ℕ) : Space (n + 1) ≃ₗᵢ[ℝ] SlicedSpace n := by
  have h := (WithLp.linearEquiv 2 ℝ (ℝ × Space n)).finrank_eq
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, add_comm] at h
  exact ((stdOrthonormalBasis ℝ (SlicedSpace n)).reindex (finCongr h)).repr.symm

private def slicedVolumeEquiv (n : ℕ) : Space (n + 1) ≃ᵐ ℝ × Space n :=
  (sliceIsometry n).toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm

private theorem sliced_preserving (n : ℕ) : MeasurePreserving (slicedVolumeEquiv n) :=
  (WithLp.volume_preserving_ofLp ℝ (Space n)).comp (sliceIsometry n).measurePreserving

/-- Integrating the area profile over the whole diameter recovers the ball volume. -/
theorem unitVolume_succ_eq_integral (n : ℕ) :
    unitVolume (n + 1) = unitVolume n * ∫ t in (-1 : ℝ)..1, profile n t := by
  have hs : (slicedVolumeEquiv n) ⁻¹' sliceCap n (-1) = unitBall (n + 1) := by
    ext x
    have hn := WithLp.prod_norm_sq_eq_of_L2 (sliceIsometry n x)
    rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs] at hn
    change (-1 ≤ (sliceIsometry n x).fst ∧
      (sliceIsometry n x).fst ^ 2 + ‖(sliceIsometry n x).snd‖ ^ 2 ≤ 1) ↔
      x ∈ unitBall (n + 1)
    rw [← hn]
    simp only [unitBall, mem_closedBall, dist_zero_right,
      ← sq_le_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 1), one_pow]
    constructor
    · exact And.right
    · intro hx
      refine ⟨?_, hx⟩
      by_contra! hneg
      nlinarith [sq_nonneg ‖(sliceIsometry n x).snd‖,
        mul_pos (by linarith : 0 < -1 - (sliceIsometry n x).fst)
          (by linarith : 0 < 1 - (sliceIsometry n x).fst)]
  have hv := (sliced_preserving n).measure_preimage (measurable_sliceCap n (-1)).nullMeasurableSet
  rw [hs, volume_sliceCap n (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1)] at hv
  have hn : 0 ≤ ∫ t in (-1 : ℝ)..1, profile n t := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => Real.rpow_nonneg ?_ _
    have ht' : |t| ≤ 1 := abs_le.mpr ht
    nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht'), sq_abs t]
  simp [unitVolume, hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal hn, mul_comm]

def lens {n : ℕ} (x : Space n) (r : ℝ) : Set (Space n) :=
  {y | ‖y‖ ≤ r ∧ ‖x + y‖ ≤ r}

theorem measurable_lens {n : ℕ} (x : Space n) (r : ℝ) : MeasurableSet (lens x r) := by
  change MeasurableSet ({y : Space n | ‖y‖ ≤ r} ∩ {y : Space n | ‖x + y‖ ≤ r})
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const)

private def axis (n : ℕ) : Space (n + 1) :=
  (sliceIsometry n).symm (WithLp.toLp 2 (1, 0))

private theorem norm_axis (n : ℕ) : ‖axis n‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
  simp [axis]

private def sliceLens (n : ℕ) (r : ℝ) : Set (ℝ × Space n) :=
  {z | z.1 ^ 2 + ‖z.2‖ ^ 2 ≤ 1 ∧ (r + z.1) ^ 2 + ‖z.2‖ ^ 2 ≤ 1}

private theorem measurable_sliceLens (n : ℕ) (r : ℝ) : MeasurableSet (sliceLens n r) := by
  change MeasurableSet ({z : ℝ × Space n | z.1 ^ 2 + ‖z.2‖ ^ 2 ≤ 1} ∩
    {z : ℝ × Space n | (r + z.1) ^ 2 + ‖z.2‖ ^ 2 ≤ 1})
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const)

private theorem volume_sliceLens (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (sliceLens n r) = 2 * volume (sliceCap n (r/2)) := by
  let A := Neg.neg ⁻¹' sliceCap n (r/2)
  let B : Set (ℝ × Space n) := {z | -(r/2) < z.1 ∧ (r + z.1)^2 + ‖z.2‖^2 ≤ 1}
  let C : Set (ℝ × Space n) := {z | -(r/2) ≤ z.1 ∧ (r + z.1)^2 + ‖z.2‖^2 ≤ 1}
  let move : (ℝ × Space n) → ℝ × Space n := fun z => (r, 0) + z
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const (by fun_prop : Measurable fun z : ℝ × Space n => z.1)).inter
      (measurableSet_le (by fun_prop :
        Measurable fun z : ℝ × Space n => (r + z.1)^2 + ‖z.2‖^2) measurable_const)
  have hC : C = move ⁻¹' sliceCap n (r/2) := by
    ext z
    change ((-(r/2) ≤ z.1) ∧ _) ↔ (r/2 ≤ r + z.1 ∧ (r + z.1)^2 + ‖0 + z.2‖^2 ≤ 1)
    simp only [zero_add]
    exact and_congr_left' (by constructor <;> intro h <;> linarith)
  have heq : volume B = volume C := by
    apply measure_congr
    rw [ae_eq_set]
    constructor
    · have h : B \ C = ∅ := by
        ext z
        change (_ ∧ ¬ _) ↔ False
        simp only [B, C, mem_setOf_eq]
        exact ⟨fun h => h.2 ⟨h.1.1.le, h.1.2⟩, False.elim⟩
      simp [h]
    · have h : C \ B ⊆ ({-(r/2)} : Set ℝ) ×ˢ (univ : Set (Space n)) := by
        intro z hz
        exact ⟨le_antisymm (le_of_not_gt fun h => hz.2 ⟨h, hz.1.2⟩) hz.1.1, trivial⟩
      refine eq_bot_mono (measure_mono h) ?_
      rw [volume_eq_prod, prod_prod, measure_singleton, zero_mul]
      rfl
  have hUnion : sliceLens n r = A ∪ B := by
    ext z
    have hA : z ∈ A ↔ z.1 ≤ -(r/2) ∧ z.1^2 + ‖z.2‖^2 ≤ 1 := by
      change (r/2 ≤ -z.1 ∧ (-z.1)^2 + ‖-z.2‖^2 ≤ 1) ↔ _
      rw [norm_neg, neg_sq]
      exact and_congr_left' (by constructor <;> intro h <;> linarith)
    rw [mem_union, hA]
    change (z.1^2 + ‖z.2‖^2 ≤ 1 ∧ (r + z.1)^2 + ‖z.2‖^2 ≤ 1) ↔ _
    change (_ ∧ _) ↔ (_ ∧ _) ∨ (-(r/2) < z.1 ∧ (r + z.1)^2 + ‖z.2‖^2 ≤ 1)
    constructor
    · intro hz
      exact (le_or_gt z.1 (-(r/2))).elim
        (fun h => Or.inl ⟨h, hz.1⟩) (fun h => Or.inr ⟨h, hz.2⟩)
    · rintro (h | h)
      · have hmul := mul_nonneg hr (show 0 ≤ -(r/2) - z.1 by linarith [h.1])
        exact ⟨h.2, by nlinarith [h.2, hmul]⟩
      · have hmul := mul_nonneg hr (show 0 ≤ z.1 + r/2 by linarith [h.1])
        exact ⟨by nlinarith [h.2, hmul], h.2⟩
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro z hz hz'
    have h : (r/2) ≤ -z.1 := hz.1
    have h' : -(r/2) < z.1 := hz'.1
    linarith
  have hNeg : MeasurePreserving (Neg.neg : ℝ × Space n → ℝ × Space n) := by
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure (Space n)))
  have hMove : MeasurePreserving move := by
    exact (measurePreserving_add_left volume r).prod
      (measurePreserving_add_left volume (0 : Space n))
  have hVolA : volume A = volume (sliceCap n (r/2)) :=
    hNeg.measure_preimage (measurable_sliceCap n (r/2)).nullMeasurableSet
  have hVolC : volume C = volume (sliceCap n (r/2)) :=
    hC ▸ hMove.measure_preimage (measurable_sliceCap n (r/2)).nullMeasurableSet
  rw [hUnion, measure_union hd hB, heq, hVolA, hVolC, two_mul]

private theorem volume_lens_axis (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    volume (lens (r • axis n) 1) =
      2 * (ENNReal.ofReal (∫ t in (r/2)..1, profile n t) * volume (unitBall n)) := by
  have hs : (slicedVolumeEquiv n) ⁻¹' sliceLens n r = lens (r • axis n) 1 := by
    ext x
    have sq_norm (y : Space (n + 1)) := WithLp.prod_norm_sq_eq_of_L2 (sliceIsometry n y)
    simp only [LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs] at sq_norm
    have hxy : sliceIsometry n (r • axis n + x) =
        WithLp.toLp 2 (r, (0 : Space n)) + sliceIsometry n x := by
      rw [map_add, map_smul]
      simp [axis, ← WithLp.toLp_smul, Prod.smul_mk]
    have h := sq_norm (r • axis n + x)
    rw [hxy] at h
    simp at h
    change (((sliceIsometry n x).fst)^2 + ‖(sliceIsometry n x).snd‖^2 ≤ 1 ∧
      (r + (sliceIsometry n x).fst)^2 + ‖(sliceIsometry n x).snd‖^2 ≤ 1) ↔
      ‖x‖ ≤ 1 ∧ ‖r • axis n + x‖ ≤ 1
    rw [← sq_norm x, ← h, ← sq_le_sq₀ (norm_nonneg x) (zero_le_one' ℝ),
      ← sq_le_sq₀ (norm_nonneg (r • axis n + x)) (zero_le_one' ℝ), one_pow]
  rw [← hs, (sliced_preserving n).measure_preimage (measurable_sliceLens n r).nullMeasurableSet,
    volume_sliceLens n hr.1, volume_sliceCap n]
  have h₀ := hr.1
  have h₂ := hr.2
  exact ⟨by linarith, by linarith⟩

private theorem volume_lens_eq_of_norm_eq {n : ℕ} {u v : Space n}
    (h : ‖u‖ = ‖v‖) (r : ℝ) : volume (lens u r) = volume (lens v r) := by
  let f := (ℝ ∙ (u - v))ᗮ.reflection
  have hf : f u = v := Submodule.reflection_sub h
  rw [← f.measurePreserving.measure_preimage (measurable_lens v r).nullMeasurableSet]
  congr 1
  ext y
  change (‖y‖ ≤ r ∧ ‖u + y‖ ≤ r) ↔ (‖f y‖ ≤ r ∧ ‖v + f y‖ ≤ r)
  rw [← hf, ← map_add, f.norm_map, f.norm_map]

/-- The normalized overlap of two unit balls in dimension `n + 1` at separation `r`. -/
def lensProfile (n : ℕ) (r : ℝ) : ℝ :=
  2 * (unitVolume n / unitVolume (n+1)) * ∫ t in (r/2)..1, profile n t

theorem lensProfile_eq_volume (n : ℕ) (x : Space (n+1)) (hx : ‖x‖ ≤ 2) :
    lensProfile n ‖x‖ = (volume (lens x 1)).toReal / unitVolume (n+1) := by
  have hnorm : ‖x‖ = ‖‖x‖ • axis n‖ := by simp [norm_smul, norm_axis]
  have hlow : ‖x‖ / 2 ∈ Icc (0 : ℝ) 1 := by exact ⟨by positivity, by linarith⟩
  have hj : 0 ≤ ∫ t in (‖x‖/2)..1, profile n t := by
    refine intervalIntegral.integral_nonneg hlow.2 fun t ht => Real.rpow_nonneg ?_ _
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [hlow.1, ht.1], ht.2⟩
    nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht'), sq_abs t]
  rw [volume_lens_eq_of_norm_eq hnorm, volume_lens_axis n ⟨norm_nonneg _, hx⟩]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hj]
  unfold lensProfile
  change 2 * (unitVolume n / unitVolume (n+1)) * _ = (2 * (_ * unitVolume n)) / _
  ring

private theorem volume_lens_norm (n : ℕ) (x : Space (n + 1)) :
    volume (lens x ‖x‖) = ENNReal.ofReal (‖x‖ ^ (n + 1)) * volume (lens (axis n) 1) := by
  by_cases hx : x = 0
  · subst x
    have h : lens (0 : Space (n + 1)) 0 = {0} := by
      ext z
      simp [lens]
    simp [h]
  · let r := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx
    let u : Space (n + 1) := r⁻¹ • x
    have hxu : r • u = x := by simp [u, smul_smul, hr.ne']
    have hu : ‖u‖ = ‖axis n‖ := by
      simp [u, r, norm_axis, norm_smul, hx]
    have hScale : lens x ‖x‖ = r • lens u 1 := by
      ext y
      rw [Set.mem_smul_set]
      constructor
      · intro hy
        refine ⟨r⁻¹ • y, ?_, by simp [smul_smul, hr.ne']⟩
        change ‖r⁻¹ • y‖ ≤ 1 ∧ ‖u + r⁻¹ • y‖ ≤ 1
        change ‖y‖ ≤ r ∧ ‖x + y‖ ≤ r at hy
        rw [show u + r⁻¹ • y = r⁻¹ • (x + y) by simp [u, smul_add]]
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
          inv_mul_eq_div, div_le_one hr]
        exact hy
      · rintro ⟨z, hz, rfl⟩
        change ‖r • z‖ ≤ r ∧ ‖x + r • z‖ ≤ r
        rw [← hxu, ← smul_add]
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        exact ⟨mul_le_of_le_one_right hr.le hz.1, mul_le_of_le_one_right hr.le hz.2⟩
    rw [hScale, addHaar_smul_of_nonneg volume hr.le, finrank_euclideanSpace_fin]
    congr 1
    exact volume_lens_eq_of_norm_eq hu 1

/-- Exact success probability in every positive dimension. -/
theorem successProbability_succ (n : ℕ) :
    successProbability (n + 1) =
      3 * (unitVolume n / unitVolume (n + 1)) * ∫ t in (1/2 : ℝ)..1, profile n t := by
  let d := n + 1
  let M : ℝ≥0∞ := ∫⁻ x in unitBall d, ENNReal.ofReal (‖x‖ ^ d)
  let J : ℝ := ∫ t in (1/2 : ℝ)..1, profile n t
  have hJ : 0 ≤ J := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => Real.rpow_nonneg ?_ _
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht'), sq_abs t]
  have hMoment : M * volume (unitBall d) * 2 = (volume (unitBall d)) ^ 2 := by
    have h := volume_half_ball_pair n
    have hball (x : Space d) : volume (closedBall (0 : Space d) ‖x‖) =
        ENNReal.ofReal (‖x‖ ^ d) * volume (unitBall d) := by
      rw [addHaar_closedBall' volume _ (norm_nonneg _), finrank_euclideanSpace_fin, unitBall]
    simp_rw [hball] at h
    rw [lintegral_mul_const' _ _ (volume_unitBall_ne_top _)] at h
    exact h
  have hPrimary : volume (primary d) = M * volume (lens (axis n) 1) := by
    have hsection (x : Space d) : volume (Prod.mk x ⁻¹' primary d) =
        (unitBall d).indicator (fun t => ENNReal.ofReal (‖t‖ ^ d) * volume (lens (axis n) 1)) x := by
      by_cases hx : ‖x‖ ≤ 1
      · have hx' : x ∈ unitBall d := by simpa [unitBall, mem_closedBall] using hx
        rw [indicator_of_mem hx', ← volume_lens_norm n x]
        congr 1
        ext y
        change (‖x‖ ≤ 1 ∧ ‖y‖ ≤ ‖x‖ ∧ ‖x + y‖ ≤ ‖x‖) ↔
          ‖y‖ ≤ ‖x‖ ∧ ‖x + y‖ ≤ ‖x‖
        exact and_iff_right hx
      · have hx' : x ∉ unitBall d := by simpa [unitBall, mem_closedBall] using hx
        rw [indicator_of_notMem hx']
        have : Prod.mk x ⁻¹' primary d = ∅ := by ext y; simp [primary, hx]
        simp [this]
    change (volume.prod volume) _ = _
    rw [prod_apply (measurable_primary d)]
    simp_rw [hsection]
    rw [lintegral_indicator (measurableSet_unitBall _), lintegral_mul_const']
    exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne
      (measure_mono (show lens (axis n) 1 ⊆ unitBall d from
        fun y hy => by simpa [unitBall, mem_closedBall] using hy.1))
  have hm := congrArg ENNReal.toReal hMoment
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hm
  change M.toReal * unitVolume d * 2 = (unitVolume d)^2 at hm
  have hm' : M.toReal * 2 = unitVolume d := by
    apply mul_left_cancel₀ (unitVolume_pos d).ne'
    linear_combination hm
  unfold successProbability
  have hAxis := volume_lens_axis n (r := 1) (by norm_num : (1 : ℝ) ∈ Icc 0 2)
  rw [one_smul] at hAxis
  rw [triple_volume, hPrimary, hAxis]
  change (3 * (M * (2 * (ENNReal.ofReal J * volume (unitBall n))))).toReal / (unitVolume d)^2 = _
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hJ]
  change 3 * (M.toReal * (2 * (J * unitVolume n))) / (unitVolume d)^2 =
    3 * (unitVolume n / unitVolume d) * J
  rw [show (3 : ℝ) * (M.toReal * (2 * (J * unitVolume n))) =
    3 * (M.toReal * 2) * (J * unitVolume n) by ring, hm']
  field_simp [(unitVolume_pos d).ne']

end
end SumDifference.GHZBallGeometry
