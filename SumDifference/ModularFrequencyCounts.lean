/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.DivisorGrowth
noncomputable section
open scoped BigOperators Classical
namespace SumDifference.Homogenization
variable {p : ℕ} [NeZero p]

/-- A small representative of an inverse dilation forces the multiplier
into a divisor set of one of finitely many nearby lifts of the frequency. -/
theorem modular_product_divisor_witness (ξ : ZMod p) (hξ : ξ ≠ 0)
    (m L j : ℕ) (hj : 0 < j ∧ j ≤ m) (i : ℤ) (hi : i.natAbs ≤ L)
    (he : (j : ZMod p)*(i : ZMod p) = ξ) :
    ∃ k : ℤ, k.natAbs ≤ m*L/p+1 ∧
      j ∈ ((ξ.val : ℤ)-(p : ℤ)*k).natAbs.divisors := by
  let x : ℤ := ξ.val
  have hcast : (((j : ℤ)*i : ℤ) : ZMod p) = (x : ZMod p) := by
    simpa only [x,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] using he
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hcast
  have hx : x.natAbs ≤ p := by
    dsimp only [x]
    simp only [Int.natAbs_natCast]
    exact ξ.val_lt.le
  have hab : ((p : ℤ)*k).natAbs ≤ p+m*L := by
    rw [← hk]
    calc
      _ ≤ x.natAbs+((j : ℤ)*i).natAbs := Int.natAbs_sub_le _ _
      _ ≤ _ := add_le_add hx (by
        simp only [Int.natAbs_mul,Int.natAbs_natCast]
        exact Nat.mul_le_mul hj.2 hi)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hab
  have hkb : k.natAbs ≤ m*L/p+1 := by
    have hd : k.natAbs ≤ (p+m*L)/p := (Nat.le_div_iff_mul_le (NeZero.pos p)).mpr (by
      simpa only [Nat.mul_comm] using hab)
    calc
      _ ≤ (p+m*L)/p := hd
      _ = _ := by rw [Nat.add_div_left _ (NeZero.pos p)]
  have hprod : (j : ℤ)*i = x-(p : ℤ)*k := by linarith [hk]
  have hdvd : j ∣ (x-(p : ℤ)*k).natAbs := by
    have hd : (j : ℤ) ∣ x-(p : ℤ)*k := ⟨i,hprod.symm⟩
    simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr hd)
  have hn : (x-(p : ℤ)*k).natAbs ≠ 0 := by
    intro hn
    have hz : x-(p : ℤ)*k = 0 := Int.natAbs_eq_zero.mp hn
    have hzmod := congrArg (fun z : ℤ => (z : ZMod p)) hz
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
      zero_mul,sub_zero,Int.cast_zero] at hzmod
    have hxmod : (x : ZMod p) = ξ := by simp [x]
    exact hξ (hxmod.symm.trans hzmod)
  exact ⟨k,hkb,Nat.mem_divisors.mpr ⟨hdvd,hn⟩⟩

def nearMultipliers (m L : ℕ) (ξ : ZMod p) : Finset ℕ :=
  (Finset.Icc 1 m).filter (fun j => ∃ i : ℤ,
    i.natAbs ≤ L ∧ (j : ZMod p)*(i : ZMod p) = ξ)

theorem nearMultipliers_card_divisors (ξ : ZMod p) (hξ : ξ ≠ 0) (m L : ℕ) :
    (nearMultipliers m L ξ).card ≤
      ∑ k ∈ Finset.Icc (-((m*L/p+1 : ℕ) : ℤ)) ((m*L/p+1 : ℕ) : ℤ),
        ((ξ.val : ℤ)-(p : ℤ)*k).natAbs.divisors.card := by
  let K := m*L/p+1
  let S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let F : ℤ → Finset ℕ := fun k => ((ξ.val : ℤ)-(p : ℤ)*k).natAbs.divisors
  have hsub : nearMultipliers m L ξ ⊆ S.biUnion F := by
    intro j hj
    obtain ⟨hjrange,i,hi,he⟩ := Finset.mem_filter.mp hj
    have hjm := Finset.mem_Icc.mp hjrange
    obtain ⟨k,hkb,hjk⟩ := modular_product_divisor_witness ξ hξ m L j
      ⟨by omega,hjm.2⟩ i hi he
    have hkInt : (k.natAbs : ℤ) ≤ (K : ℤ) := by exact_mod_cast hkb
    rw [Int.natCast_natAbs] at hkInt
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_Icc.mpr (abs_le.mp hkInt),hjk⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)

/-- A constant depending only on the exponent controls every modulus,
frequency and short-multiplier window. -/
theorem nearMultipliers_card_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (m L : ℕ) (ξ : ZMod q), ξ ≠ 0 →
      ((nearMultipliers m L ξ).card : ℝ) ≤
        C*(2*((m*L/q+1 : ℕ) : ℝ)+1)*
          ((q : ℝ)*(((m*L/q+1 : ℕ) : ℝ)+1))^ε := by
  obtain ⟨C,hC,hdiv⟩ := card_divisors_le_rpow ε hε
  refine ⟨C,hC,?_⟩
  intro q hq m L ξ hξ
  let K : ℕ := m*L/q+1
  let S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hc : S.card = 2*K+1 := by
    dsimp only [S]
    rw [Int.card_Icc]
    omega
  have hcount : ((nearMultipliers m L ξ).card : ℝ) ≤
      ∑ k ∈ S, (((ξ.val : ℤ)-(q : ℤ)*k).natAbs.divisors.card : ℝ) := by
    exact_mod_cast nearMultipliers_card_divisors ξ hξ m L
  have hn (k : ℤ) (hk : k ∈ S) : ((ξ.val : ℤ)-(q : ℤ)*k).natAbs ≤ q*(K+1) := by
    have hkInt : |k| ≤ (K : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
    rw [← Int.natCast_natAbs] at hkInt
    have hkNat : k.natAbs ≤ K := by exact_mod_cast hkInt
    calc
      _ ≤ (ξ.val : ℤ).natAbs+((q : ℤ)*k).natAbs := Int.natAbs_sub_le _ _
      _ = ξ.val+q*k.natAbs := by simp only [Int.natAbs_mul,Int.natAbs_natCast]
      _ ≤ q+q*K := add_le_add ξ.val_lt.le (Nat.mul_le_mul_left q hkNat)
      _ = _ := by ring
  change ((nearMultipliers m L ξ).card : ℝ) ≤ C*(2*(K : ℝ)+1)*((q : ℝ)*((K : ℝ)+1))^ε
  calc
    _ ≤ ∑ k ∈ S, (((ξ.val : ℤ)-(q : ℤ)*k).natAbs.divisors.card : ℝ) := hcount
    _ ≤ ∑ _ ∈ S, C*((q*(K+1) : ℕ) : ℝ)^ε := by
      apply Finset.sum_le_sum
      intro k hk
      exact (hdiv _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn k hk) hε.le) hC.le)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hc]; push_cast; ring

/-- Uniform near-frequency counts at the natural Fourier cutoff t*q/m. -/
theorem nearMultipliers_scaled_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (m t : ℕ) (_ : 1 ≤ t) (ξ : ZMod q), ξ ≠ 0 →
        ((nearMultipliers m (t*q/m) ξ).card : ℝ) ≤
          D*(q : ℝ)^ε*(t : ℝ)^(1+ε) := by
  obtain ⟨C,hC,hcount⟩ := nearMultipliers_card_rpow ε hε
  refine ⟨5*C*3^ε,by positivity,?_⟩
  intro q hq m t ht ξ hξ
  let L : ℕ := t*q/m
  let K : ℕ := m*L/q+1
  have hml : m*L ≤ t*q := by
    simpa only [L,Nat.mul_comm] using Nat.div_mul_le_self (t*q) m
  have hK : K ≤ t+1 := by
    have hd : m*L/q ≤ t := Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using hml)
    dsimp only [K]
    omega
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hKR : (K : ℝ) ≤ (t : ℝ)+1 := by exact_mod_cast hK
  have h1 : 2*(K : ℝ)+1 ≤ 5*(t : ℝ) := by linarith
  have h2 : (q : ℝ)*((K : ℝ)+1) ≤ 3*(q : ℝ)*(t : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (show (K : ℝ)+1 ≤ 3*(t : ℝ) by linarith)
      (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    nlinarith
  change ((nearMultipliers m L ξ).card : ℝ) ≤ _
  calc
    _ ≤ C*(2*(K : ℝ)+1)*((q : ℝ)*((K : ℝ)+1))^ε := hcount q m L ξ hξ
    _ ≤ C*(5*(t : ℝ))*(3*(q : ℝ)*(t : ℝ))^ε := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left h1 hC.le
      · exact Real.rpow_le_rpow (by positivity) h2 hε.le
      · positivity
      · positivity
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg t),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Nat.cast_nonneg q),
        Real.rpow_add (by positivity : (0 : ℝ) < t),Real.rpow_one]
      ring

end SumDifference.Homogenization
