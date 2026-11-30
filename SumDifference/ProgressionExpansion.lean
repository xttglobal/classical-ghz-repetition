/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.DyadicFourier
import SumDifference.InverseDilations
import SumDifference.EnergySelection

noncomputable section
open scoped BigOperators Classical Pointwise Topology
open Filter
namespace SumDifference.Homogenization
variable {p : ℕ} [Fact p.Prime]

def shortMultiplierUnit (j : ℕ) : (ZMod p)ˣ :=
  if h : (j : ZMod p) ≠ 0 then Units.mk0 (j : ZMod p) h else 1

theorem shortMultiplierUnit_val (m j : ℕ) (hm : m < p) (hj : j ∈ Finset.Icc 1 m) :
    (shortMultiplierUnit (p := p) j).val = (j : ZMod p) := by
  have h := Finset.mem_Icc.mp hj
  have hjp : j < p := h.2.trans_lt hm
  have hn : (j : ZMod p) ≠ 0 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hjp,ZMod.val_zero] at hv
    omega
  simp only [shortMultiplierUnit,dif_pos hn,Units.val_mk0]

/-- A uniform energy estimate for every short interval and every subset of
a prime field. The constant is chosen before the prime, length and set. -/
theorem progression_total_energy (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [Fact q.Prime] (m : ℕ), 0 < m → m < q →
      ∀ A : Finset (ZMod q),
      (q : ℝ)*(∑ j ∈ Finset.Icc 1 m,
        convolutionEnergy A (inverseDilate (shortMultiplierUnit j) (initialInterval m))) ≤
        (m : ℝ)*(A.card : ℝ)^2*(m : ℝ)^2+
          C*(q : ℝ)^ε*(m : ℝ)^2*(q : ℝ)*(A.card : ℝ) := by
  obtain ⟨C,hC,hF⟩ := interval_inverse_dilation_fourier_sum ε hε hε1
  refine ⟨C,hC,?_⟩
  intro q hq m hm hmq A
  have hc : (Finset.Icc 1 m).card = m := by rw [Nat.card_Icc]; omega
  have h := inverseInterval_total_energy (Finset.Icc 1 m) (shortMultiplierUnit (p := q))
    A m hmq.le (C*(q : ℝ)^ε*(m : ℝ)^2) (by positivity) (fun ξ hξ =>
      hF q m hm hmq.le ξ hξ (fun j => ((shortMultiplierUnit (p := q) j)⁻¹).val*ξ) (by
        intro j hj
        rw [← shortMultiplierUnit_val m j hmq hj,← mul_assoc,Units.mul_inv,one_mul]))
  simpa only [hc] using h

/-- At least half of the short multipliers expand any set of density
at least 1/m. -/
theorem progression_expansion_many (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [Fact q.Prime] (m : ℕ), 0 < m → m < q →
      ∀ A : Finset (ZMod q), q ≤ A.card*m →
      m ≤ 2*((Finset.Icc 1 m).filter (fun j =>
        (q : ℝ) ≤ 2*(1+C*(q : ℝ)^ε)*
          ((A+inverseDilate (shortMultiplierUnit j) (initialInterval m)).card : ℝ))).card := by
  obtain ⟨C,hC,henergy⟩ := progression_total_energy ε hε hε1
  refine ⟨C,hC,?_⟩
  intro q hq m hm hmq A hmass
  have hp : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmassR : (q : ℝ) ≤ (A.card : ℝ)*(m : ℝ) := by exact_mod_cast hmass
  have hA : (0 : ℝ) < A.card := by
    have hn : 0 < A.card := by nlinarith [(Fact.out : q.Prime).pos]
    exact_mod_cast hn
  let U : ℝ := (A.card : ℝ)^2*(m : ℝ)^2/(q : ℝ)+C*(q : ℝ)^ε*(A.card : ℝ)*(m : ℝ)
  let E : ℕ → ℝ := fun j => convolutionEnergy A
    (inverseDilate (shortMultiplierUnit j) (initialInterval m))
  have hU : 0 < U := by dsimp only [U]; positivity
  have hc : (Finset.Icc 1 m).card = m := by rw [Nat.card_Icc]; omega
  have hident : (q : ℝ)*((m : ℝ)*U) =
      (m : ℝ)*(A.card : ℝ)^2*(m : ℝ)^2+
        C*(q : ℝ)^ε*(m : ℝ)^2*(q : ℝ)*(A.card : ℝ) := by
    dsimp only [U]
    field_simp
  have hs : ∑ j ∈ Finset.Icc 1 m, E j ≤ ((Finset.Icc 1 m).card : ℝ)*U := by
    rw [hc]
    apply (mul_le_mul_iff_of_pos_left hp).mp
    rw [hident]
    exact henergy q m hm hmq A
  have hhalf := half_below_twice_average (Finset.Icc 1 m) E U hU
    (fun j _ => convolutionEnergy_nonneg _ _) hs
  rw [hc] at hhalf
  apply hhalf.trans
  apply Nat.mul_le_mul_left 2
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hjrange,hjE⟩ := Finset.mem_filter.mp hj
  apply Finset.mem_filter.mpr
  refine ⟨hjrange,?_⟩
  let w : ℝ := (A.card : ℝ)*(m : ℝ)
  have hw : 0 < w := mul_pos hA hmR
  have hUbound : (q : ℝ)*U ≤ (1+C*(q : ℝ)^ε)*w^2 := by
    have hwm := mul_le_mul_of_nonneg_right hmassR hw.le
    have hCwm := mul_le_mul_of_nonneg_left hwm (show 0 ≤ C*(q : ℝ)^ε by positivity)
    dsimp only [U,w] at *
    field_simp
    nlinarith
  have hEbound : (q : ℝ)*E j ≤ 2*(1+C*(q : ℝ)^ε)*w^2 := by
    calc
      _ ≤ (q : ℝ)*(2*U) := mul_le_mul_of_nonneg_left hjE hp.le
      _ = 2*((q : ℝ)*U) := by ring
      _ ≤ 2*((1+C*(q : ℝ)^ε)*w^2) := mul_le_mul_of_nonneg_left hUbound (by norm_num)
      _ = _ := by ring
  let B : Finset (ZMod q) := inverseDilate (shortMultiplierUnit j) (initialInterval m)
  have hBcard : B.card = m := by
    dsimp only [B]
    rw [inverseDilate_card,initialInterval_card m hmq.le]
  have hCS : w^2 ≤ ((A+B).card : ℝ)*E j := by
    have h := sumset_card_mul_convolution_energy A B
    rw [hBcard] at h
    simpa only [w,mul_pow,E,B,convolutionEnergy] using h
  have hfinal : (q : ℝ)*w^2 ≤ (2*(1+C*(q : ℝ)^ε)*((A+B).card : ℝ))*w^2 := by
    calc
      _ ≤ (q : ℝ)*(((A+B).card : ℝ)*E j) := mul_le_mul_of_nonneg_left hCS hp.le
      _ = ((A+B).card : ℝ)*((q : ℝ)*E j) := by ring
      _ ≤ ((A+B).card : ℝ)*(2*(1+C*(q : ℝ)^ε)*w^2) :=
        mul_le_mul_of_nonneg_left hEbound (Nat.cast_nonneg _)
      _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hw)).mp hfinal

/-- For every prescribed power loss, sufficiently large prime fields admit
at least half of the short multipliers with that expansion. -/
theorem progression_expansion_power (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ P : ℕ, ∀ (q : ℕ) [Fact q.Prime], P ≤ q → ∀ m : ℕ, 0 < m → m < q →
      ∀ A : Finset (ZMod q), q ≤ A.card*m →
      m ≤ 2*((Finset.Icc 1 m).filter (fun j =>
        (q : ℝ)^(1-δ) ≤
          ((A+inverseDilate (shortMultiplierUnit j) (initialInterval m)).card : ℝ))).card := by
  obtain ⟨C,hC,hexpand⟩ := progression_expansion_many (δ/2) (by linarith) (by linarith)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^(δ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < δ/2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨P,hP⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (4+4*C)))
  refine ⟨P,?_⟩
  intro q hq hPq m hm hmq A hmass
  apply (hexpand q m hm hmq A hmass).trans
  apply Nat.mul_le_mul_left 2
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hjrange,hcard⟩ := Finset.mem_filter.mp hj
  apply Finset.mem_filter.mpr
  refine ⟨hjrange,?_⟩
  have hp : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  let x : ℝ := (q : ℝ)^(δ/2)
  have hx : 4+4*C ≤ x := hP q hPq
  have hxpos : 0 < x := by dsimp only [x]; positivity
  have hb : 2*(1+C*x) ≤ x^2 := by
    have h1 : 4 ≤ x := by linarith
    have h2 : 4*C ≤ x := by linarith
    nlinarith
  have hx2 : x^2 = (q : ℝ)^δ := by
    dsimp only [x]
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]
    congr 1
    norm_num
  have hco : 2*(1+C*(q : ℝ)^(δ/2)) ≤ (q : ℝ)^δ := by rwa [hx2] at hb
  have hout : (q : ℝ) ≤ (q : ℝ)^δ*
      ((A+inverseDilate (shortMultiplierUnit j) (initialInterval m)).card : ℝ) :=
    hcard.trans (mul_le_mul_of_nonneg_right hco (Nat.cast_nonneg _))
  have hd : (q : ℝ)/(q : ℝ)^δ ≤
      ((A+inverseDilate (shortMultiplierUnit j) (initialInterval m)).card : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hout)
  rw [Real.rpow_sub hp,Real.rpow_one]
  exact hd

end SumDifference.Homogenization
