/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-! Finite-support laws with arbitrary real atom weights. -/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace Foundations.Entropy
structure FiniteLaw (α : Type*) where
  toPMF : PMF α
  finite_support : toPMF.support.Finite
namespace FiniteLaw
variable {α β γ : Type*}
def support (p : FiniteLaw α) : Finset α := p.finite_support.toFinset
def mass (p : FiniteLaw α) (a : α) : ℝ := (p.toPMF a).toReal
@[simp] theorem mem_support (p : FiniteLaw α) (a : α) :
    a ∈ p.support ↔ p.toPMF a ≠ 0 := by simp [support, PMF.mem_support_iff]
@[simp] theorem mass_nonneg (p : FiniteLaw α) (a : α) : 0 ≤ p.mass a := ENNReal.toReal_nonneg
theorem mass_le_one (p : FiniteLaw α) (a : α) : p.mass a ≤ 1 := by
  simpa [mass] using ENNReal.toReal_mono ENNReal.one_ne_top (p.toPMF.coe_le_one a)
@[simp] theorem mass_eq_zero (p : FiniteLaw α) (a : α) : p.mass a = 0 ↔ a ∉ p.support := by
  simp [mass, ENNReal.toReal_eq_zero_iff, p.toPMF.apply_ne_top]
theorem mass_pos (p : FiniteLaw α) {a : α} (ha : a ∈ p.support) : 0 < p.mass a :=
  lt_of_le_of_ne (p.mass_nonneg a) (Ne.symm ((p.mass_eq_zero a).not.mpr (not_not.mpr ha)))
theorem support_nonempty (p : FiniteLaw α) : p.support.Nonempty := by
  simpa [support] using p.toPMF.support_nonempty
theorem sum_pmf (p : FiniteLaw α) : ∑ a ∈ p.support, p.toPMF a = 1 := by
  rw [← p.toPMF.tsum_coe]
  exact (tsum_eq_sum fun a ha => by simpa using ha).symm
@[simp] theorem sum_mass (p : FiniteLaw α) : ∑ a ∈ p.support, p.mass a = 1 := by
  simp only [mass]
  rw [← ENNReal.toReal_sum (fun a _ => p.toPMF.apply_ne_top a), sum_pmf]
  simp
@[ext] theorem ext {p q : FiniteLaw α} (h : p.toPMF = q.toPMF) : p = q := by
  cases p; cases q; cases h; rfl
theorem ext_mass {p q : FiniteLaw α} (h : ∀ a, p.mass a = q.mass a) : p = q := by
  apply ext
  apply PMF.ext
  intro a
  exact (ENNReal.toReal_eq_toReal_iff' (p.toPMF.apply_ne_top a) (q.toPMF.apply_ne_top a)).mp (h a)

/-- Nonnegative real weights with finite support and exact total mass one. -/
def ofWeights (A : Finset α) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hs : ∑ a ∈ A, w a = 1) (hz : ∀ a ∉ A, w a = 0) : FiniteLaw α where
  toPMF := PMF.ofFinset (fun a => ENNReal.ofReal (w a)) A
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw a), hs]; simp)
    (fun a ha => by simp [hz a ha])
  finite_support := A.finite_toSet.subset (by
    intro a ha
    by_contra h
    simpa [PMF.mem_support_iff, hz a h] using ha)
@[simp] theorem mass_ofWeights (A : Finset α) (w : α → ℝ) (hw hs hz) (a : α) :
    (ofWeights A w hw hs hz).mass a = w a := by
  simp [mass, ofWeights, PMF.ofFinset_apply, ENNReal.toReal_ofReal (hw a)]
/-- Exact rational weight tables are an additional constructor. -/
def ofRationalWeights (A : Finset α) (w : α → ℚ) (hw : ∀ a, 0 ≤ w a)
    (hs : ∑ a ∈ A, w a = 1) (hz : ∀ a ∉ A, w a = 0) : FiniteLaw α :=
  ofWeights A (fun a => (w a : ℝ)) (fun a => by exact_mod_cast hw a)
    (by exact_mod_cast hs) (fun a ha => by simp [hz a ha])
def dirac (a : α) : FiniteLaw α where
  toPMF := PMF.pure a
  finite_support := by simp
@[simp] theorem support_dirac (a : α) : (dirac a).support = {a} := by
  classical
  ext b
  simp [dirac, PMF.pure_apply]
@[simp] theorem mass_dirac_self (a : α) : (dirac a).mass a = 1 := by simp [mass, dirac]
def map (f : α → β) (p : FiniteLaw α) : FiniteLaw β where
  toPMF := p.toPMF.map f
  finite_support := by rw [PMF.support_map]; exact p.finite_support.image f
@[simp] theorem support_map (f : α → β) (p : FiniteLaw α) :
    (map f p).support = p.support.image f := by
  classical
  ext b
  simp [support, map, PMF.support_map]
@[simp] theorem map_comp (g : β → γ) (f : α → β) (p : FiniteLaw α) :
    map g (map f p) = map (g ∘ f) p := ext (PMF.map_comp _ _ _)
@[simp] theorem map_const (p : FiniteLaw α) (b : β) : map (fun _ => b) p = dirac b :=
  ext (PMF.map_const _ _)
/-- Pushforward masses are finite sums over the original support. -/
theorem mass_map (f : α → β) (p : FiniteLaw α) (b : β) :
    (map f p).mass b = ∑ a ∈ p.support, if f a = b then p.mass a else 0 := by
  classical
  have ht : (p.toPMF.map f) b = ∑ a ∈ p.support, if f a = b then p.toPMF a else 0 := by
    rw [PMF.map_apply, tsum_eq_sum (s := p.support)]
    · simp only [eq_comm]
    · intro a ha
      simp [show p.toPMF a = 0 from by simpa using ha]
  rw [mass, map, ht, ENNReal.toReal_sum]
  · apply sum_congr rfl; intro a ha; split_ifs <;> simp [mass]
  · intro a ha; split_ifs <;> simp [p.toPMF.apply_ne_top]
theorem map_congr (p : FiniteLaw α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : map f p = map g p := by
  apply ext_mass
  intro b
  rw [mass_map, mass_map]
  exact sum_congr rfl (fun a ha => by rw [h a ha])

@[simp] theorem map_id (p : FiniteLaw α) : map id p = p := ext (PMF.map_id _)

theorem mass_map_of_injOn (f : α → β) (p : FiniteLaw α)
    (hf : Set.InjOn f (p.support : Set α)) {a : α} (ha : a ∈ p.support) :
    (map f p).mass (f a) = p.mass a := by
  classical
  rw [mass_map, sum_eq_single a]
  · simp
  · intro b hb hba
    simp only [ite_eq_right_iff]
    intro h
    exact (hba (hf hb ha h)).elim
  · simp [ha]
def prod (p : FiniteLaw α) (q : FiniteLaw β) : FiniteLaw (α × β) :=
  ofWeights (p.support ×ˢ q.support) (fun z => p.mass z.1 * q.mass z.2)
    (fun z => mul_nonneg (p.mass_nonneg _) (q.mass_nonneg _))
    (by simp [sum_product, ← mul_sum, ← sum_mul])
    (by intro z hz; simp only [mem_product, not_and_or] at hz
        rcases hz with h | h <;> simp [(mass_eq_zero _ _).mpr h])
@[simp] theorem mass_prod (p : FiniteLaw α) (q : FiniteLaw β) (z : α × β) :
    (prod p q).mass z = p.mass z.1 * q.mass z.2 := by simp [prod]
/-- The product PMF has the product of its factor atom weights. -/
@[simp] theorem toPMF_prod_apply (p : FiniteLaw α) (q : FiniteLaw β) (z : α × β) :
    (prod p q).toPMF z = p.toPMF z.1 * q.toPMF z.2 := by
  change ENNReal.ofReal (p.mass z.1 * q.mass z.2) = _
  rw [ENNReal.ofReal_mul (p.mass_nonneg _)]
  simp [mass, ENNReal.ofReal_toReal, PMF.apply_ne_top]

@[simp] theorem support_prod (p : FiniteLaw α) (q : FiniteLaw β) :
    (prod p q).support = p.support ×ˢ q.support := by
  classical
  ext z
  apply not_iff_not.mp
  simp only [← mass_eq_zero, mass_prod, mem_product, not_and_or, mul_eq_zero]
def fst (p : FiniteLaw (α × β)) := map Prod.fst p
def snd (p : FiniteLaw (α × β)) := map Prod.snd p
def joint (p : FiniteLaw α) (X : α → β) (Y : α → γ) := map (fun a => (X a, Y a)) p
@[simp] theorem fst_prod (p : FiniteLaw α) (q : FiniteLaw β) : fst (prod p q) = p := by
  apply ext_mass
  intro a
  rw [fst, mass_map, support_prod, sum_product]
  simp only [mass_prod, sum_ite_irrel, ← mul_sum, sum_mass, mul_one, sum_const_zero]
  rw [sum_eq_single a]
  · simp
  · intro b hb hba; simp [hba]
  · intro ha; simp [(mass_eq_zero _ _).mpr ha]

@[simp] theorem snd_prod (p : FiniteLaw α) (q : FiniteLaw β) : snd (prod p q) = q := by
  apply ext_mass
  intro b
  rw [snd, mass_map, support_prod, sum_product, sum_comm]
  simp only [mass_prod, sum_ite_irrel, ← sum_mul, sum_mass, one_mul, sum_const_zero]
  rw [sum_eq_single b]
  · simp
  · intro a ha hab; simp [hab]
  · intro hb; simp [(mass_eq_zero _ _).mpr hb]

def uniform (A : Finset α) (hA : A.Nonempty) : FiniteLaw α := by
  classical
  exact ofWeights A (fun a => if a ∈ A then (A.card : ℝ)⁻¹ else 0)
    (fun a => by split_ifs <;> positivity)
    (by simp [ne_of_gt (show (0 : ℝ) < A.card from Nat.cast_pos.mpr hA.card_pos)])
    (fun a ha => by simp [ha])
@[simp] theorem mass_uniform (A : Finset α) (hA : A.Nonempty) (a : α) :
    (uniform A hA).mass a = if a ∈ A then (A.card : ℝ)⁻¹ else 0 := by
  classical
  simp [uniform]
@[simp] theorem support_uniform (A : Finset α) (hA : A.Nonempty) :
    (uniform A hA).support = A := by
  classical
  ext a
  apply not_iff_not.mp
  rw [← mass_eq_zero, mass_uniform]
  have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  by_cases ha : a ∈ A <;> simp [ha, hc]
/-- The ambient measurable structure for this interface is explicitly discrete. -/
def toMeasure (p : FiniteLaw α) : @MeasureTheory.Measure α ⊤ := @PMF.toMeasure α ⊤ p.toPMF
@[simp] theorem toMeasure_singleton (p : FiniteLaw α) (a : α) :
    p.toMeasure {a} = p.toPMF a := by
  letI : MeasurableSpace α := ⊤
  exact p.toPMF.toMeasure_apply_singleton a trivial
@[simp] theorem toMeasure_univ (p : FiniteLaw α) : p.toMeasure Set.univ = 1 := by
  letI : MeasurableSpace α := ⊤
  change p.toPMF.toMeasure Set.univ = 1
  exact MeasureTheory.measure_univ
end FiniteLaw
end Foundations.Entropy
