/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
noncomputable section
open scoped Classical
namespace SumDifference.Homogenization

theorem integerRow_no_wrap (p m : ℕ) (a b : ℤ) (u v : ℤ × ℤ)
    (hu : 0 ≤ u.1 ∧ u.1 < m ∧ 0 ≤ u.2 ∧ u.2 < m)
    (hv : 0 ≤ v.1 ∧ v.1 < m ∧ 0 ≤ v.2 ∧ v.2 < m)
    (hsize : (|a| + |b|)*(m : ℤ) < p)
    (he : ((a*u.1+b*u.2 : ℤ) : ZMod p) = ((a*v.1+b*v.2 : ℤ) : ZMod p)) :
    a*u.1+b*u.2 = a*v.1+b*v.2 := by
  have hx : |v.1-u.1| ≤ (m : ℤ) := by rw [abs_le]; constructor <;> omega
  have hy : |v.2-u.2| ≤ (m : ℤ) := by rw [abs_le]; constructor <;> omega
  have hd : |(a*v.1+b*v.2)-(a*u.1+b*u.2)| ≤ (|a| + |b|)*(m : ℤ) := by
    calc
      _ = |a*(v.1-u.1)+b*(v.2-u.2)| := by congr 1; ring
      _ ≤ |a*(v.1-u.1)| + |b*(v.2-u.2)| := abs_add_le _ _
      _ = |a| * |v.1-u.1| + |b| * |v.2-u.2| := by rw [abs_mul,abs_mul]
      _ ≤ |a| * (m : ℤ)+|b| * (m : ℤ) := add_le_add
        (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      _ = _ := by ring
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp he
  have hz := Int.eq_zero_of_abs_lt_dvd hdiv (hd.trans_lt hsize)
  exact (sub_eq_zero.mp hz).symm

theorem integerRow_modular_image_card (p m : ℕ) (a b : ℤ) (G : Finset (ℤ × ℤ))
    (hG : ∀ u ∈ G, 0 ≤ u.1 ∧ u.1 < m ∧ 0 ≤ u.2 ∧ u.2 < m)
    (hsize : (|a| + |b|)*(m : ℤ) < p) :
    ((G.image (fun u => a*u.1+b*u.2)).image (fun z : ℤ => (z : ZMod p))).card =
      (G.image (fun u => a*u.1+b*u.2)).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact integerRow_no_wrap p m a b u v (hG u hu) (hG v hv) hsize he

end SumDifference.Homogenization
