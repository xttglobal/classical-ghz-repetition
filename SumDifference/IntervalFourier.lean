/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.FiniteFourier
noncomputable section
open scoped BigOperators Classical
open Finset AddChar
namespace SumDifference.Homogenization
variable {p : ℕ} [NeZero p]

theorem stdAddChar_sub_one_lower (ξ : ZMod p) :
    4*|(ξ.valMinAbs : ℝ)|/(p : ℝ) ≤ ‖ZMod.stdAddChar ξ-1‖ := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  let z : ℤ := ξ.valMinAbs
  have hz : |(z : ℝ)| ≤ (p : ℝ)/2 := by
    have h := ξ.valMinAbs_mem_Ioc
    have h1 : -(p : ℝ) < (z : ℝ)*2 := by exact_mod_cast h.1
    have h2 : (z : ℝ)*2 ≤ (p : ℝ) := by exact_mod_cast h.2
    rw [abs_le]
    constructor <;> linarith
  have he : ZMod.stdAddChar ξ = Complex.exp (Complex.I*((2*Real.pi*(z : ℝ)/(p : ℝ) : ℝ) : ℂ)) := by
    rw [← ξ.coe_valMinAbs,ZMod.stdAddChar_coe]
    congr 1
    dsimp only [z]
    push_cast
    ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one]
  have ht : |Real.pi*(z : ℝ)/(p : ℝ)| ≤ Real.pi/2 := by
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    nlinarith [Real.pi_pos]
  have hs := Real.mul_abs_le_abs_sin ht
  have habs : |Real.pi*(z : ℝ)/(p : ℝ)| = Real.pi*|(z : ℝ)|/(p : ℝ) := by
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hp]
  rw [habs] at hs
  have hleft : (2/Real.pi)*(Real.pi*|(z : ℝ)|/(p : ℝ)) = 2*|(z : ℝ)|/(p : ℝ) := by
    field_simp
  rw [hleft] at hs
  have harg : (2*Real.pi*(z : ℝ)/(p : ℝ))/2 = Real.pi*(z : ℝ)/(p : ℝ) := by ring
  rw [harg,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change 4*|(z : ℝ)|/(p : ℝ) ≤ _
  calc
    _ = 2*(2*|(z : ℝ)|/(p : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

theorem geometric_char_sum_bound (ξ : ZMod p) (m : ℕ) :
    ‖∑ j ∈ Finset.range m, (ZMod.stdAddChar ξ)^j‖*‖ZMod.stdAddChar ξ-1‖ ≤ 2 := by
  rw [← norm_mul,geom_sum_mul]
  calc
    _ ≤ ‖(ZMod.stdAddChar ξ)^m‖+‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = _ := by norm_num [norm_pow,ZMod.stdAddChar_apply]

theorem geometric_char_sum_norm_le (ξ : ZMod p) (hξ : ξ ≠ 0) (m : ℕ) :
    ‖∑ j ∈ Finset.range m, (ZMod.stdAddChar ξ)^j‖ ≤
      (p : ℝ)/(2*|(ξ.valMinAbs : ℝ)|) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hz : ξ.valMinAbs ≠ 0 := fun he => hξ ((ZMod.valMinAbs_eq_zero ξ).mp he)
  have hzR : (ξ.valMinAbs : ℝ) ≠ 0 := by exact_mod_cast hz
  have ha : 0 < |(ξ.valMinAbs : ℝ)| := abs_pos.mpr hzR
  have hlow := stdAddChar_sub_one_lower ξ
  have hgeom := geometric_char_sum_bound ξ m
  have he := (mul_le_mul_of_nonneg_left hlow
    (norm_nonneg (∑ j ∈ Finset.range m, (ZMod.stdAddChar ξ)^j))).trans hgeom
  have hv : ‖∑ j ∈ Finset.range m, (ZMod.stdAddChar ξ)^j‖*
      (4*|(ξ.valMinAbs : ℝ)|) ≤ 2*(p : ℝ) := by
    apply (div_le_iff₀ hp).mp
    convert he using 1
    ring
  apply (le_div_iff₀ (show 0 < 2*|(ξ.valMinAbs : ℝ)| by positivity)).mpr
  nlinarith

theorem geometric_char_sum_norm_le_length (ξ : ZMod p) (m : ℕ) :
    ‖∑ j ∈ Finset.range m, (ZMod.stdAddChar ξ)^j‖ ≤ (m : ℝ) := by
  calc
    _ ≤ ∑ j ∈ Finset.range m, ‖(ZMod.stdAddChar ξ)^j‖ := norm_sum_le _ _
    _ = _ := by simp [norm_pow,ZMod.stdAddChar_apply]

def initialInterval (m : ℕ) : Finset (ZMod p) :=
  (Finset.range m).image (fun j : ℕ => (j : ZMod p))

omit [NeZero p] in
theorem natCast_injective_range (m : ℕ) (hm : m ≤ p) :
    Set.InjOn (fun j : ℕ => (j : ZMod p)) (Finset.range m) := by
  intro j hj k hk he
  have hjp : j < p := (Finset.mem_range.mp hj).trans_le hm
  have hkp : k < p := (Finset.mem_range.mp hk).trans_le hm
  have hv := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt hjp,ZMod.val_natCast_of_lt hkp] at hv

omit [NeZero p] in
theorem initialInterval_card (m : ℕ) (hm : m ≤ p) :
    (initialInterval (p := p) m).card = m := by
  rw [initialInterval,Finset.card_image_of_injOn (natCast_injective_range m hm),Finset.card_range]

theorem dft_initialInterval (m : ℕ) (hm : m ≤ p) (ξ : ZMod p) :
    ZMod.dft (finiteIndicator (initialInterval m)) ξ =
      ∑ j ∈ Finset.range m, (ZMod.stdAddChar (-ξ))^j := by
  rw [dft_finiteIndicator,initialInterval,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j hj
    have he : -((j : ZMod p)*ξ) = j • (-ξ) := by rw [nsmul_eq_mul]; ring
    rw [he,AddChar.map_nsmul_eq_pow]
  · exact natCast_injective_range m hm

theorem dft_initialInterval_norm_le_length (m : ℕ) (hm : m ≤ p) (ξ : ZMod p) :
    ‖ZMod.dft (finiteIndicator (initialInterval m)) ξ‖ ≤ (m : ℝ) := by
  rw [dft_initialInterval m hm]
  exact geometric_char_sum_norm_le_length (-ξ) m

theorem dft_initialInterval_norm_le_decay (m : ℕ) (hm : m ≤ p)
    (ξ : ZMod p) (hξ : ξ ≠ 0) :
    ‖ZMod.dft (finiteIndicator (initialInterval m)) ξ‖ ≤
      (p : ℝ)/(2*|(ξ.valMinAbs : ℝ)|) := by
  rw [dft_initialInterval m hm]
  have he := geometric_char_sum_norm_le (-ξ) (neg_ne_zero.mpr hξ) m
  have habs : |((-ξ).valMinAbs : ℝ)| = |(ξ.valMinAbs : ℝ)| := by
    have he := congrArg (fun n : ℕ => (n : ℝ)) (ZMod.natAbs_valMinAbs_neg ξ)
    simpa only [Nat.cast_natAbs,Int.cast_abs] using he
  rwa [habs] at he

theorem dft_initialInterval_norm_le (m : ℕ) (hm : m ≤ p)
    (ξ : ZMod p) (hξ : ξ ≠ 0) :
    ‖ZMod.dft (finiteIndicator (initialInterval m)) ξ‖ ≤
      min (m : ℝ) ((p : ℝ)/(2*|(ξ.valMinAbs : ℝ)|)) :=
  le_min (dft_initialInterval_norm_le_length m hm ξ)
    (dft_initialInterval_norm_le_decay m hm ξ hξ)

theorem dft_initialInterval_sq_le_length (m : ℕ) (hm : m ≤ p) (ξ : ZMod p) :
    ‖ZMod.dft (finiteIndicator (initialInterval m)) ξ‖^2 ≤ (m : ℝ)^2 :=
  pow_le_pow_left₀ (norm_nonneg _) (dft_initialInterval_norm_le_length m hm ξ) 2

theorem dft_initialInterval_sq_le_decay (m : ℕ) (hm : m ≤ p)
    (ξ : ZMod p) (hξ : ξ ≠ 0) :
    ‖ZMod.dft (finiteIndicator (initialInterval m)) ξ‖^2 ≤
      (p : ℝ)^2/(4*|(ξ.valMinAbs : ℝ)|^2) := by
  have he := pow_le_pow_left₀ (norm_nonneg _)
    (dft_initialInterval_norm_le_decay m hm ξ hξ) 2
  simpa only [div_pow,mul_pow,show (2 : ℝ)^2 = 4 by norm_num] using he

end SumDifference.Homogenization
