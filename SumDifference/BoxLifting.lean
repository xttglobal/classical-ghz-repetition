/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.BoxGeometry
import SumDifference.IntervalFourier
import SumDifference.IntegerRowLifting

noncomputable section
open scoped BigOperators Classical Pointwise
namespace SumDifference.Homogenization

def rectangleAffine {p : ℕ} (d t : ZMod p) (z : ℤ × ℤ) : ZMod p × ZMod p :=
  (t+d*(z.1 : ZMod p),d*(z.2 : ZMod p))

def integerRectangle {p : ℕ} (H : Finset (ZMod p × ZMod p))
    (m : ℕ) (d t : ZMod p) : Finset (ℤ × ℤ) :=
  (integerBox m).filter (fun z => rectangleAffine d t z ∈ H)

theorem integerRectangle_coords {p : ℕ} (H : Finset (ZMod p × ZMod p))
    (m : ℕ) (d t : ZMod p) (z : ℤ × ℤ) (hz : z ∈ integerRectangle H m d t) :
    0 ≤ z.1 ∧ z.1 < (m+1 : ℕ) ∧ 0 ≤ z.2 ∧ z.2 < (m+1 : ℕ) := by
  obtain ⟨hbox,hH⟩ := Finset.mem_filter.mp hz
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hbox
  obtain ⟨hx0,hxm⟩ := Finset.mem_Ico.mp hx
  obtain ⟨hy1,hym⟩ := Finset.mem_Icc.mp hy
  push_cast
  omega

theorem integerRectangle_image {p : ℕ} [Fact p.Prime]
    (H : Finset (ZMod p × ZMod p)) (m : ℕ) (d t : ZMod p) :
    (integerRectangle H m d t).image (rectangleAffine d t) =
      rectanglePoints H (initialInterval m) (positiveInterval p m) d t := by
  ext q
  constructor
  · intro hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hbox,hH⟩ := Finset.mem_filter.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hbox
    obtain ⟨hx0,hxm⟩ := Finset.mem_Ico.mp hx
    obtain ⟨hy1,hym⟩ := Finset.mem_Icc.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨hH,?_,?_⟩
    · apply Finset.mem_image.mpr
      refine ⟨(z.1 : ZMod p),?_,?_⟩
      · apply Finset.mem_image.mpr
        refine ⟨z.1.toNat,Finset.mem_range.mpr ?_,?_⟩
        · omega
        · simpa only [Int.cast_natCast] using
            congrArg (fun n : ℤ => (n : ZMod p)) (Int.toNat_of_nonneg hx0)
      · dsimp only [rectangleAffine]
        ring
    · apply Finset.mem_image.mpr
      refine ⟨(z.2 : ZMod p),?_,rfl⟩
      simp only [positiveInterval,Finset.mem_image]
      refine ⟨z.2.toNat,Finset.mem_Icc.mpr ?_,?_⟩
      · omega
      · simpa only [Int.cast_natCast] using
          congrArg (fun n : ℤ => (n : ZMod p))
            (Int.toNat_of_nonneg (by omega : 0 ≤ z.2))
  · intro hq
    obtain ⟨hqH,hqx,hqy⟩ := Finset.mem_filter.mp hq
    obtain ⟨i,hi,hix⟩ := Finset.mem_image.mp hqx
    obtain ⟨j,hj,hjy⟩ := Finset.mem_image.mp hqy
    obtain ⟨n,hn,hni⟩ := Finset.mem_image.mp hi
    simp only [positiveInterval,Finset.mem_image] at hj
    obtain ⟨k,hk,hkj⟩ := hj
    have heq : rectangleAffine d t ((n : ℤ),(k : ℤ)) = q := by
      apply Prod.ext
      · dsimp only [rectangleAffine]
        rw [Int.cast_natCast,hni,hix]
        ring
      · dsimp only [rectangleAffine]
        rw [Int.cast_natCast,hkj,hjy]
    apply Finset.mem_image.mpr
    refine ⟨((n : ℤ),(k : ℤ)),Finset.mem_filter.mpr ⟨?_,?_⟩,heq⟩
    · apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_Ico.mpr
        constructor
        · exact Int.natCast_nonneg _
        · dsimp only
          exact_mod_cast Finset.mem_range.mp hn
      · apply Finset.mem_Icc.mpr
        constructor
        · dsimp only
          exact_mod_cast (Finset.mem_Icc.mp hk).1
        · dsimp only
          exact_mod_cast (Finset.mem_Icc.mp hk).2
    · rw [heq]
      exact hqH

theorem integerRectangle_row_card {p : ℕ} [Fact p.Prime]
    (H : Finset (ZMod p × ZMod p)) (m : ℕ) (d t : ZMod p) (hd : d ≠ 0)
    (a b : ℤ) (hsize : (|a| + |b|)*((m+1 : ℕ) : ℤ) < p) :
    ((integerRectangle H m d t).image (fun z => a*z.1+b*z.2)).card =
      ((rectanglePoints H (initialInterval m) (positiveInterval p m) d t).image
        (fun z => (a : ZMod p)*z.1+(b : ZMod p)*z.2)).card := by
  have hi : ((rectanglePoints H (initialInterval m) (positiveInterval p m) d t).image
        (fun z => (a : ZMod p)*z.1+(b : ZMod p)*z.2)) =
      (((integerRectangle H m d t).image (fun z => a*z.1+b*z.2)).image
        (fun n : ℤ => (n : ZMod p))).image (fun w => (a : ZMod p)*t+d*w) := by
    rw [← integerRectangle_image H m d t]
    simp only [Finset.image_image]
    congr 1
    funext z
    dsimp only [rectangleAffine,Function.comp_def]
    push_cast
    ring
  have hf : Function.Injective (fun w : ZMod p => (a : ZMod p)*t+d*w) := by
    intro x y he
    exact mul_left_cancel₀ hd (add_left_cancel he)
  calc
    _ = (((integerRectangle H m d t).image (fun z => a*z.1+b*z.2)).image
        (fun n : ℤ => (n : ZMod p))).card :=
      (integerRow_modular_image_card p (m+1) a b (integerRectangle H m d t)
        (integerRectangle_coords H m d t) hsize).symm
    _ = ((((integerRectangle H m d t).image (fun z => a*z.1+b*z.2)).image
        (fun n : ℤ => (n : ZMod p))).image (fun w => (a : ZMod p)*t+d*w)).card :=
      (Finset.card_image_of_injective _ hf).symm
    _ = _ := congrArg Finset.card hi.symm

theorem integerRectangle_vertical_card {p : ℕ} [Fact p.Prime]
    (H : Finset (ZMod p × ZMod p)) (m : ℕ) (d t : ZMod p) (hd : d ≠ 0)
    (hsize : m+1 < p) :
    ((integerRectangle H m d t).image Prod.snd).card =
      ((rectanglePoints H (initialInterval m) (positiveInterval p m) d t).image Prod.snd).card := by
  simpa only [zero_mul,one_mul,zero_add,Int.cast_zero,Int.cast_one] using
    integerRectangle_row_card H m d t hd 0 1 (by
      simp only [abs_zero,abs_one,zero_add,one_mul]
      exact_mod_cast hsize)

end SumDifference.Homogenization
