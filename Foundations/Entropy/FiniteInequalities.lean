/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Entropy.FiniteConditional

/-! Finite entropy inequalities. Natural-log Jensen is
`Real.concaveOn_negMulLog.le_map_sum`. These are finite-support laws on arbitrary types. -/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace Foundations.Entropy
open FiniteLaw
variable {α β ι : Type*}

/-- Entropy cannot increase under a deterministic pushforward. -/
theorem entropy_map_le (f : α → β) (p : FiniteLaw α) : entropy (map f p) ≤ entropy p := by
  have h := chain_rule (map (fun a => (a,f a)) p)
  rw [entropy_map_of_injective _ _ (fun _ _ he => congrArg Prod.fst he)] at h
  have hs : snd (map (fun a => (a,f a)) p) = map f p := by
    simp [snd, Function.comp_def]
  rw [hs] at h
  have hn := condEntropy_nonneg (map (fun a => (a,f a)) p)
  linarith

namespace FiniteLaw
/-- Enlarging a support cover preserves total mass. -/
theorem sum_mass_cover (p : FiniteLaw α) (A : Finset α) (hA : p.support ⊆ A) :
    ∑ a ∈ A, p.mass a = 1 := by
  rw [← p.sum_mass]
  exact (sum_subset hA (fun a _ ha => (p.mass_eq_zero a).mpr ha)).symm

/-- Finite convex mixtures allow zero weights and arbitrary real masses. -/
def mixture (I : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hs : ∑ i ∈ I, w i = 1) (p : ι → FiniteLaw α) : FiniteLaw α :=
  ofWeights (I.biUnion (fun i => (p i).support)) (fun a => ∑ i ∈ I, w i * (p i).mass a)
    (fun a => sum_nonneg (fun i hi => mul_nonneg (hw i hi) ((p i).mass_nonneg a)))
    (by
      rw [sum_comm]
      simp_rw [← mul_sum]
      have hh : ∀ i ∈ I, ∑ a ∈ I.biUnion (fun j => (p j).support), (p i).mass a = 1 := by
        intro i hi
        apply sum_mass_cover
        intro a ha
        exact mem_biUnion.mpr ⟨i,hi,ha⟩
      calc
        _ = ∑ i ∈ I, w i := sum_congr rfl (fun i hi => by rw [hh i hi, mul_one])
        _ = 1 := hs)
    (by
      intro a ha
      apply sum_eq_zero
      intro i hi
      have hp : a ∉ (p i).support := fun hp => ha (mem_biUnion.mpr ⟨i,hi,hp⟩)
      simp [(mass_eq_zero _ _).mpr hp])

@[simp] theorem mass_mixture (I : Finset ι) (w : ι → ℝ) (hw hs) (p : ι → FiniteLaw α) (a : α) :
    (mixture I w hw hs p).mass a = ∑ i ∈ I, w i * (p i).mass a := by simp [mixture]

theorem support_mixture_subset (I : Finset ι) (w : ι → ℝ) (hw hs) (p : ι → FiniteLaw α) :
    (mixture I w hw hs p).support ⊆ I.biUnion (fun i => (p i).support) := by
  intro a ha
  by_contra hh
  have hz : (mixture I w hw hs p).mass a = 0 := by
    rw [mass_mixture]
    apply sum_eq_zero
    intro i hi
    have hp : a ∉ (p i).support := fun hp => hh (mem_biUnion.mpr ⟨i,hi,hp⟩)
    simp [(mass_eq_zero _ _).mpr hp]
  exact (mass_eq_zero _ _).mp hz ha
end FiniteLaw

/-- The entropy of a finite mixture bounds the weighted entropies from below. -/
theorem entropy_mixture_ge (I : Finset ι) (w : ι → ℝ) (hw hs) (p : ι → FiniteLaw α) :
    (∑ i ∈ I, w i * entropy (p i)) ≤ entropy (mixture I w hw hs p) := by
  let A := I.biUnion (fun i => (p i).support)
  have hA : ∀ i ∈ I, (p i).support ⊆ A := fun i hi a ha => mem_biUnion.mpr ⟨i,hi,ha⟩
  rw [entropy_eq_sum_of_support_subset _ A (support_mixture_subset I w hw hs p)]
  calc
    _ = ∑ i ∈ I, ∑ a ∈ A, w i * Real.negMulLog ((p i).mass a) := by
      apply sum_congr rfl
      intro i hi
      rw [entropy_eq_sum_of_support_subset _ A (hA i hi), mul_sum]
    _ = ∑ a ∈ A, ∑ i ∈ I, w i * Real.negMulLog ((p i).mass a) := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      rw [mass_mixture]
      simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum hw hs
        (fun i _ => (p i).mass_nonneg a)

/-- Every finite support cover gives the natural-log cardinality bound. -/
theorem entropy_le_log_card (p : FiniteLaw α) (A : Finset α) (hA : p.support ⊆ A) :
    entropy p ≤ Real.log (A.card : ℝ) := by
  have hpos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (p.support_nonempty.mono hA).card_pos
  have hc := hpos.ne'
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := A)
    (w := fun _ => (A.card : ℝ)⁻¹) (p := p.mass)
    (fun _ _ => inv_nonneg.mpr hpos.le)
    (by simp [hc]) (fun a _ => p.mass_nonneg a)
  simp only [smul_eq_mul, ← mul_sum, p.sum_mass_cover A hA, mul_one] at hj
  have hm := mul_le_mul_of_nonneg_left hj hpos.le
  rw [entropy_eq_sum_of_support_subset p A hA]
  have he : (A.card : ℝ) * Real.negMulLog ((A.card : ℝ)⁻¹) = Real.log (A.card : ℝ) := by
    simp [Real.negMulLog, Real.log_inv, hc]
  simpa only [← mul_assoc, mul_inv_cancel₀ hc, one_mul, he] using hm


namespace FiniteLaw

theorem support_subset_product_marginals (p : FiniteLaw (α × β)) :
    p.support ⊆ (fst p).support ×ˢ (snd p).support := by
  intro z hz
  apply mem_product.mpr
  constructor <;> simpa only [fst, snd, support_map] using mem_image_of_mem _ hz

/-- Marginal masses sum the joint fibres, including zero atoms. -/
theorem mass_fst_eq_sum (p : FiniteLaw (α × β)) (x : α) :
    (fst p).mass x = ∑ y ∈ (snd p).support, p.mass (x,y) := by
  rw [fst, mass_map]
  have he : (∑ z ∈ p.support, if z.1 = x then p.mass z else 0) =
      ∑ z ∈ (fst p).support ×ˢ (snd p).support, if z.1 = x then p.mass z else 0 := by
    apply sum_subset p.support_subset_product_marginals
    intro z _ hz
    simp [(mass_eq_zero _ _).mpr hz]
  rw [he, sum_product, sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [sum_eq_single x]
  · simp
  · intro a ha hax; simp [hax]
  · intro hx
    have hz : (x,y) ∉ p.support := fun hz => hx (mem_product.mp (p.support_subset_product_marginals hz)).1
    simp [(mass_eq_zero _ _).mpr hz]

/-- The marginal is exactly the mixture of its positive normalized fibres. -/
theorem fst_eq_conditional_mixture (p : FiniteLaw (α × β)) :
    fst p = mixture (snd p).support.attach (fun y => (snd p).mass y)
      (fun y _ => (snd p).mass_nonneg y)
      (by rw [sum_attach]; exact sum_mass _)
      (fun y => conditional p y y.property) := by
  apply ext_mass
  intro x
  rw [mass_mixture, mass_fst_eq_sum]
  simp_rw [mass_conditional]
  have he : ∀ y : {y // y ∈ (snd p).support},
      (snd p).mass y * (p.mass (x,y) / (snd p).mass y) = p.mass (x,y) := by
    intro y
    exact mul_div_cancel₀ _ ((snd p).mass_pos y.property).ne'
  simp_rw [he]
  exact (sum_attach _ _).symm
end FiniteLaw

theorem condEntropy_le (p : FiniteLaw (α × β)) : condEntropy p ≤ entropy (fst p) := by
  rw [fst_eq_conditional_mixture]
  exact entropy_mixture_ge _ _ _ _ _

theorem joint_subadditive (p : FiniteLaw (α × β)) :
    entropy p ≤ entropy (fst p) + entropy (snd p) := by
  have h := chain_rule p
  have hc := condEntropy_le p
  linarith

/-- Zero entropy means exactly one atom in the support. -/
theorem entropy_eq_zero_iff (p : FiniteLaw α) : entropy p = 0 ↔ p.support.card = 1 := by
  constructor
  · intro he
    have hall : ∀ a ∈ p.support, p.mass a = 1 := by
      intro a ha
      have hn : Real.negMulLog (p.mass a) = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun a _ => Real.negMulLog_nonneg
          (p.mass_nonneg a) (p.mass_le_one a))).mp he a ha
      have hp := p.mass_pos ha
      have hl : Real.log (p.mass a) = 0 := (mul_eq_zero.mp hn).resolve_left (neg_ne_zero.mpr hp.ne')
      exact Real.eq_one_of_pos_of_log_eq_zero hp hl
    have hs := p.sum_mass
    have hc : ∑ a ∈ p.support, p.mass a = (p.support.card : ℝ) := by
      calc
        _ = ∑ _a ∈ p.support, (1 : ℝ) := sum_congr rfl hall
        _ = _ := by simp
    rw [hc] at hs
    exact_mod_cast hs
  · intro hc
    obtain ⟨a,ha⟩ := card_eq_one.mp hc
    have hm : p.mass a = 1 := by simpa [ha] using p.sum_mass
    simp [entropy, ha, hm]

end Foundations.Entropy
