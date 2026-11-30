/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

noncomputable section
open scoped BigOperators Classical Pointwise
namespace SumDifference.Homogenization
variable {K : Type*} [Field K] [DecidableEq K]

def rectanglePoints (H : Finset (K × K)) (I J : Finset K) (d t : K) : Finset (K × K) :=
  H.filter (fun z => z.1-t ∈ I.image (fun i => d*i) ∧ z.2 ∈ J.image (fun j => d*j))

def rectangleRowWindow (I J : Finset K) (a b d : K) : Finset K :=
  (I ×ˢ J).image (fun z => d*(a*z.1+b*z.2))

theorem rectangle_vertical_subset (H : Finset (K × K)) (I J : Finset K) (d t : K) :
    (rectanglePoints H I J d t).image Prod.snd ⊆ J.image (fun j => d*j) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  exact (Finset.mem_filter.mp hz).2.2

theorem rectangle_vertical_card (H : Finset (K × K)) (I J : Finset K) (d t : K) :
    ((rectanglePoints H I J d t).image Prod.snd).card ≤ J.card :=
  (Finset.card_le_card (rectangle_vertical_subset H I J d t)).trans Finset.card_image_le

theorem rectangle_zero_vertical_card (H : Finset (K × K)) (I J : Finset K) (t : K) :
    ((rectanglePoints H I J 0 t).image Prod.snd).card ≤ 1 := by
  have hs : (rectanglePoints H I J 0 t).image Prod.snd ⊆ {0} := by
    apply (rectangle_vertical_subset H I J 0 t).trans
    intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    simp
  simpa only [Finset.card_singleton] using Finset.card_le_card hs

theorem rectangle_nonzero_dilation (H : Finset (K × K)) (I J : Finset K) (d t : K)
    (hy : 1 < ((rectanglePoints H I J d t).image Prod.snd).card) : d ≠ 0 := by
  intro hd
  subst d
  exact (not_lt_of_ge (rectangle_zero_vertical_card H I J t)) hy

theorem rectangle_row_subset (H : Finset (K × K)) (I J : Finset K) (a b d t : K) :
    (rectanglePoints H I J d t).image (fun z => a*z.1+b*z.2) ⊆
      (H.image (fun z => a*z.1+b*z.2)).filter
        (fun q => q-a*t ∈ rectangleRowWindow I J a b d) := by
  intro q hq
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hzH,hx,hy⟩ := Finset.mem_filter.mp hz
  obtain ⟨i,hi,hix⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,hjy⟩ := Finset.mem_image.mp hy
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨z,hzH,rfl⟩,?_⟩
  apply Finset.mem_image.mpr
  refine ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,?_⟩
  dsimp only
  rw [← hjy]
  have hx' : z.1 = t+d*i := by rw [hix]; ring
  rw [hx']
  ring

theorem rectangle_row_card (H : Finset (K × K)) (I J : Finset K) (a b d t : K) :
    ((rectanglePoints H I J d t).image (fun z => a*z.1+b*z.2)).card ≤
      ((H.image (fun z => a*z.1+b*z.2)).filter
        (fun q => q-a*t ∈ rectangleRowWindow I J a b d)).card :=
  Finset.card_le_card (rectangle_row_subset H I J a b d t)

def integerBox (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico 0 (m : ℤ) ×ˢ Finset.Icc 1 (m : ℤ)

theorem integerBox_row_card (m : ℕ) (hm : 0 < m) (a b : ℤ) :
    ((integerBox m).image (fun z => a*z.1+b*z.2)).card ≤
      (2*(a.natAbs+b.natAbs)+1)*m := by
  let C : ℕ := a.natAbs+b.natAbs
  let Q : ℤ := (C*m : ℕ)
  have hsub : (integerBox m).image (fun z => a*z.1+b*z.2) ⊆ Finset.Icc (-Q) Q := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    obtain ⟨hx0,hxm⟩ := Finset.mem_Ico.mp hx
    obtain ⟨hy1,hym⟩ := Finset.mem_Icc.mp hy
    have hxabs : |z.1| ≤ (m : ℤ) := by rw [abs_of_nonneg hx0]; exact hxm.le
    have hyabs : |z.2| ≤ (m : ℤ) := by rw [abs_of_nonneg (by omega)]; exact hym
    have hab : |a*z.1+b*z.2| ≤ Q := by
      calc
        _ ≤ |a*z.1| + |b*z.2| := abs_add_le _ _
        _ = |a| * |z.1| + |b| * |z.2| := by rw [abs_mul,abs_mul]
        _ ≤ |a| * (m : ℤ)+|b| * (m : ℤ) := add_le_add
          (mul_le_mul_of_nonneg_left hxabs (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hyabs (abs_nonneg _))
        _ = Q := by simp only [Q,C,Nat.cast_mul,Nat.cast_add,Int.natCast_natAbs]; ring
    exact Finset.mem_Icc.mpr (abs_le.mp hab)
  have hc : (Finset.Icc (-Q) Q).card = 2*C*m+1 := by
    rw [Int.card_Icc,show 2*C*m+1 = 2*(C*m)+1 by ring]
    dsimp only [Q]
    omega
  calc
    _ ≤ (Finset.Icc (-Q) Q).card := Finset.card_le_card hsub
    _ = 2*C*m+1 := hc
    _ ≤ (2*C+1)*m := by nlinarith

theorem integerBox_modular_row_card (p m : ℕ) (hm : 0 < m) (a b : ℤ) :
    ((integerBox m).image (fun z => ((a*z.1+b*z.2 : ℤ) : ZMod p))).card ≤
      (2*(a.natAbs+b.natAbs)+1)*m := by
  rw [show (fun z : ℤ × ℤ => ((a*z.1+b*z.2 : ℤ) : ZMod p)) =
      (fun t : ℤ => (t : ZMod p)) ∘ (fun z => a*z.1+b*z.2) by rfl,
    ← Finset.image_image]
  exact Finset.card_image_le.trans (integerBox_row_card m hm a b)

def positiveInterval (p m : ℕ) : Finset (ZMod p) :=
  (Finset.Icc 1 m).image (fun j : ℕ => (j : ZMod p))

end SumDifference.Homogenization
