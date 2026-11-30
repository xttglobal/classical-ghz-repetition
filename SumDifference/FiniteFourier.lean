/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
noncomputable section
open scoped BigOperators Classical Pointwise
open Finset AddChar
namespace SumDifference.Homogenization
variable {p : ℕ} [NeZero p]

def finiteConvolution (f g : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  ∑ u : ZMod p, f u*g (x-u)

theorem dft_pairing (f g : ZMod p → ℂ) :
    ∑ k, ZMod.dft f k*g k = ∑ x, f x*ZMod.dft g x := by
  simp only [ZMod.dft_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm k x]
  ring

theorem stdAddChar_conj (z : ZMod p) :
    starRingEnd ℂ (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  simp only [ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

theorem dft_conj (f : ZMod p → ℂ) (k : ZMod p) :
    ZMod.dft (fun x => starRingEnd ℂ (f x)) k =
      starRingEnd ℂ (ZMod.dft f (-k)) := by
  simp only [ZMod.dft_apply,smul_eq_mul,map_sum,map_mul,stdAddChar_conj]
  apply Finset.sum_congr rfl
  intro x hx
  simp

theorem dft_convolution (f g : ZMod p → ℂ) (k : ZMod p) :
    ZMod.dft (finiteConvolution f g) k = ZMod.dft f k*ZMod.dft g k := by
  rw [mul_comm (ZMod.dft f k) (ZMod.dft g k)]
  simp only [ZMod.dft_apply,smul_eq_mul,finiteConvolution,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  refine Fintype.sum_equiv (Equiv.subRight u) _ _ (fun x => ?_)
  have he : -(x*k) = -(u*k)+-((x-u)*k) := by ring
  rw [he,AddChar.map_add_eq_mul]
  simp only [Equiv.subRight_apply]
  ring

theorem dft_parseval_complex (f : ZMod p → ℂ) :
    ∑ k, ZMod.dft f k*starRingEnd ℂ (ZMod.dft f k) =
      (p : ℂ)*∑ x, f x*starRingEnd ℂ (f x) := by
  rw [dft_pairing]
  have he (x : ZMod p) :
      ZMod.dft (fun k => starRingEnd ℂ (ZMod.dft f k)) x =
        (p : ℂ)*starRingEnd ℂ (f x) := by
    rw [dft_conj,ZMod.dft_dft]
    simp
  simp only [he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem dft_parseval (f : ZMod p → ℂ) :
    ∑ k, ‖ZMod.dft f k‖^2 = (p : ℝ)*∑ x, ‖f x‖^2 := by
  have he := dft_parseval_complex f
  simp only [Complex.mul_conj] at he
  simp only [← Complex.normSq_eq_norm_sq]
  exact_mod_cast he

def finiteIndicator (A : Finset (ZMod p)) (x : ZMod p) : ℂ :=
  if x ∈ A then 1 else 0

theorem dft_finiteIndicator (A : Finset (ZMod p)) (k : ZMod p) :
    ZMod.dft (finiteIndicator A) k = ∑ x ∈ A, ZMod.stdAddChar (-(x*k)) := by
  simp [ZMod.dft_apply,finiteIndicator,smul_eq_mul]

theorem dft_finiteIndicator_zero (A : Finset (ZMod p)) :
    ZMod.dft (finiteIndicator A) 0 = (A.card : ℂ) := by
  rw [dft_finiteIndicator]
  simp

theorem dft_finiteIndicator_norm_le (A : Finset (ZMod p)) (k : ZMod p) :
    ‖ZMod.dft (finiteIndicator A) k‖ ≤ (A.card : ℝ) := by
  rw [dft_finiteIndicator]
  calc
    _ ≤ ∑ x ∈ A, ‖ZMod.stdAddChar (-(x*k))‖ := norm_sum_le _ _
    _ = _ := by simp [ZMod.stdAddChar_apply]

theorem dft_finiteIndicator_parseval (A : Finset (ZMod p)) :
    ∑ k, ‖ZMod.dft (finiteIndicator A) k‖^2 = (p : ℝ)*(A.card : ℝ) := by
  rw [dft_parseval]
  congr 1
  have he (x : ZMod p) : ‖finiteIndicator A x‖^2 = if x ∈ A then (1 : ℝ) else 0 := by
    by_cases hx : x ∈ A <;> simp [finiteIndicator,hx]
  simp_rw [he]
  simp

theorem finiteConvolution_parseval (f g : ZMod p → ℂ) :
    (p : ℝ)*∑ x, ‖finiteConvolution f g x‖^2 =
      ∑ k, ‖ZMod.dft f k‖^2*‖ZMod.dft g k‖^2 := by
  rw [← dft_parseval]
  apply Finset.sum_congr rfl
  intro k hk
  rw [dft_convolution,norm_mul,mul_pow]

theorem finiteConvolution_indicator (A B : Finset (ZMod p)) (x : ZMod p) :
    finiteConvolution (finiteIndicator A) (finiteIndicator B) x =
      ((A.filter (fun u => x-u ∈ B)).card : ℂ) := by
  simp [finiteConvolution,finiteIndicator,Finset.sum_ite]
  congr 1
  ext u
  simp [and_comm]

omit [NeZero p] in
theorem pairSumFiber_card (A B : Finset (ZMod p)) (x : ZMod p) :
    ((A ×ˢ B).filter (fun z => z.1+z.2 = x)).card =
      (A.filter (fun u => x-u ∈ B)).card := by
  apply Finset.card_bij (fun z _ => z.1)
  · intro z hz
    obtain ⟨hzAB,hzx⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzA,hzB⟩ := Finset.mem_product.mp hzAB
    apply Finset.mem_filter.mpr
    refine ⟨hzA,?_⟩
    have he : x-z.1 = z.2 := by rw [← hzx]; abel
    rwa [he]
  · intro u hu v hv huv
    obtain ⟨_,hux⟩ := Finset.mem_filter.mp hu
    obtain ⟨_,hvx⟩ := Finset.mem_filter.mp hv
    apply Prod.ext huv
    apply add_left_cancel (a := u.1)
    calc
      _ = x := hux
      _ = v.1+v.2 := hvx.symm
      _ = u.1+v.2 := by rw [huv]
  · intro u hu
    obtain ⟨huA,huB⟩ := Finset.mem_filter.mp hu
    refine ⟨(u,x-u),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA,huB⟩,?_⟩,rfl⟩
    dsimp
    abel

theorem finiteConvolution_indicator_energy (A B : Finset (ZMod p)) :
    ∑ x, ‖finiteConvolution (finiteIndicator A) (finiteIndicator B) x‖^2 =
      (Finset.addEnergy A B : ℝ) := by
  rw [Finset.addEnergy_eq_sum_sq]
  push_cast
  apply Finset.sum_congr rfl
  intro x hx
  rw [finiteConvolution_indicator,pairSumFiber_card]
  simp

theorem sumset_card_mul_convolution_energy (A B : Finset (ZMod p)) :
    (A.card : ℝ)^2*(B.card : ℝ)^2 ≤ (A+B).card*
      ∑ x, ‖finiteConvolution (finiteIndicator A) (finiteIndicator B) x‖^2 := by
  rw [finiteConvolution_indicator_energy]
  exact_mod_cast Finset.le_card_add_mul_addEnergy A B

end SumDifference.Homogenization
