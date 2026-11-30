/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.IntervalFourier

noncomputable section
open scoped BigOperators Classical Pointwise
namespace SumDifference.Homogenization
variable {p : ℕ} [NeZero p]

def inverseDilate (u : (ZMod p)ˣ) (A : Finset (ZMod p)) : Finset (ZMod p) :=
  A.image (fun x => (u⁻¹ : (ZMod p)ˣ).val*x)

omit [NeZero p] in
theorem mem_inverseDilate (u : (ZMod p)ˣ) (A : Finset (ZMod p)) (x : ZMod p) :
    x ∈ inverseDilate u A ↔ u.val*x ∈ A := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simpa only [← mul_assoc,Units.mul_inv,mul_one,one_mul] using hy
  · intro hx
    apply Finset.mem_image.mpr
    exact ⟨u.val*x,hx,by simp only [← mul_assoc,Units.inv_mul,one_mul]⟩

omit [NeZero p] in
theorem finiteIndicator_inverseDilate (u : (ZMod p)ˣ) (A : Finset (ZMod p)) :
    finiteIndicator (inverseDilate u A) = fun x => finiteIndicator A (u.val*x) := by
  funext x
  simp only [finiteIndicator,mem_inverseDilate]

omit [NeZero p] in
theorem inverseDilate_card (u : (ZMod p)ˣ) (A : Finset (ZMod p)) :
    (inverseDilate u A).card = A.card := by
  apply Finset.card_image_of_injective
  intro x y he
  have h := congrArg (fun z => u.val*z) he
  simpa only [← mul_assoc,Units.mul_inv,one_mul] using h

theorem dft_inverseDilate (u : (ZMod p)ˣ) (A : Finset (ZMod p)) (ξ : ZMod p) :
    ZMod.dft (finiteIndicator (inverseDilate u A)) ξ =
      ZMod.dft (finiteIndicator A) ((u⁻¹ : (ZMod p)ˣ).val*ξ) := by
  rw [finiteIndicator_inverseDilate]
  exact ZMod.dft_comp_unitMul _ u ξ

def convolutionEnergy (A B : Finset (ZMod p)) : ℝ :=
  ∑ x : ZMod p, ‖finiteConvolution (finiteIndicator A) (finiteIndicator B) x‖^2

theorem convolutionEnergy_nonneg (A B : Finset (ZMod p)) :
    0 ≤ convolutionEnergy A B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem inverseInterval_energy_fourier (A : Finset (ZMod p)) (u : (ZMod p)ˣ) (m : ℕ) :
    (p : ℝ)*convolutionEnergy A (inverseDilate u (initialInterval m)) =
      ∑ ξ : ZMod p, ‖ZMod.dft (finiteIndicator A) ξ‖^2*
        ‖ZMod.dft (finiteIndicator (initialInterval m)) ((u⁻¹ : (ZMod p)ˣ).val*ξ)‖^2 := by
  rw [convolutionEnergy,finiteConvolution_parseval]
  simp_rw [dft_inverseDilate]

/-- A uniform nonzero-frequency estimate gives the aggregate additive
energy of inverse-dilated intervals, with the zero frequency explicit. -/
theorem inverseInterval_total_energy {α : Type*} [DecidableEq α]
    (J : Finset α) (u : α → (ZMod p)ˣ) (A : Finset (ZMod p))
    (m : ℕ) (hm : m ≤ p) (B : ℝ) (hB : 0 ≤ B)
    (hFourier : ∀ ξ : ZMod p, ξ ≠ 0 →
      ∑ j ∈ J, ‖ZMod.dft (finiteIndicator (initialInterval m))
        ((u j)⁻¹.val*ξ)‖^2 ≤ B) :
    (p : ℝ)*(∑ j ∈ J, convolutionEnergy A (inverseDilate (u j) (initialInterval m))) ≤
      (J.card : ℝ)*(A.card : ℝ)^2*(m : ℝ)^2+B*(p : ℝ)*(A.card : ℝ) := by
  let f : ZMod p → ℝ := fun ξ => ‖ZMod.dft (finiteIndicator A) ξ‖^2
  let g : ZMod p → ℝ := fun ξ => ∑ j ∈ J,
    ‖ZMod.dft (finiteIndicator (initialInterval m)) ((u j)⁻¹.val*ξ)‖^2
  have hz : f 0*g 0 = (J.card : ℝ)*(A.card : ℝ)^2*(m : ℝ)^2 := by
    simp [f,g,dft_finiteIndicator_zero,initialInterval_card m hm]
    ring
  have he : (p : ℝ)*(∑ j ∈ J, convolutionEnergy A (inverseDilate (u j) (initialInterval m))) =
      ∑ ξ : ZMod p, f ξ*g ξ := by
    rw [Finset.mul_sum]
    simp_rw [inverseInterval_energy_fourier]
    rw [Finset.sum_comm]
    simp only [f,g,Finset.mul_sum]
  rw [he,← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)),hz]
  rw [add_comm (∑ x ∈ Finset.univ.erase (0 : ZMod p), f x*g x)]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ ξ ∈ (Finset.univ.erase (0 : ZMod p)), f ξ*B := by
      apply Finset.sum_le_sum
      intro ξ hξ
      apply mul_le_mul_of_nonneg_left (hFourier ξ (Finset.mem_erase.mp hξ).1)
      exact sq_nonneg _
    _ ≤ ∑ ξ : ZMod p, f ξ*B := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      intro ξ _ _
      exact mul_nonneg (sq_nonneg _) hB
    _ = B*(p : ℝ)*(A.card : ℝ) := by
      rw [← Finset.sum_mul]
      dsimp only [f]
      rw [dft_finiteIndicator_parseval]
      ring

end SumDifference.Homogenization
