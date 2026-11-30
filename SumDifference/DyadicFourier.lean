/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.IntervalFourier
import SumDifference.ModularFrequencyCounts

noncomputable section
open scoped BigOperators Classical
namespace SumDifference.Homogenization

/-- A finite cover with a bound on each selected layer controls the total weight.
The layers may overlap. -/
theorem finite_layer_sum_le {α : Type*} [DecidableEq α]
    (J : Finset α) (L : ℕ) (S : ℕ → Finset α) (f : α → ℝ) (w : ℕ → ℝ)
    (hw : ∀ l, 0 ≤ w l)
    (hcover : ∀ j ∈ J, ∃ l ∈ Finset.range L, j ∈ S l ∧ f j ≤ w l) :
    ∑ j ∈ J, f j ≤ ∑ l ∈ Finset.range L, ((S l).card : ℝ)*w l := by
  calc
    _ ≤ ∑ j ∈ J, ∑ l ∈ Finset.range L, if j ∈ S l then w l else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨l,hl,hjl,hf⟩ := hcover j hj
      apply hf.trans
      have hs := Finset.single_le_sum
        (fun k (_ : k ∈ Finset.range L) =>
          show 0 ≤ (if j ∈ S k then w k else 0) by split_ifs <;> simp_all) hl
      simpa only [if_pos hjl] using hs
    _ = ∑ l ∈ Finset.range L, ∑ j ∈ J, if j ∈ S l then w l else 0 :=
      Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l hl
      rw [← Finset.sum_filter]
      calc
        _ = ((J.filter (fun j => j ∈ S l)).card : ℝ)*w l := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card (show J.filter (fun j => j ∈ S l) ⊆ S l from
            fun j hj => (Finset.mem_filter.mp hj).2)) (hw l)

variable {p : ℕ} [NeZero p]

/-- Every centered modular representative lies below the final dyadic cutoff. -/
theorem valMinAbs_le_last_cutoff (m : ℕ) (hm : 0 < m) (η : ZMod p) :
    η.valMinAbs.natAbs ≤ 2^m*p/m := by
  have ha : η.valMinAbs.natAbs ≤ p := by
    have h := η.valMinAbs_mem_Ioc
    have h1 := h.1
    have h2 := h.2
    have hz : |η.valMinAbs| ≤ (p : ℤ) := by rw [abs_le]; constructor <;> omega
    rw [← Int.natCast_natAbs] at hz
    exact_mod_cast hz
  have hpow : m ≤ 2^m := (Nat.lt_pow_self (by decide : 1 < 2)).le
  apply (Nat.le_div_iff_mul_le hm).mpr
  calc
    _ ≤ p*m := Nat.mul_le_mul_right m ha
    _ ≤ p*2^m := Nat.mul_le_mul_left p hpow
    _ = _ := Nat.mul_comm _ _

/-- At the first dyadic cutoff containing a frequency, its squared interval
Fourier coefficient is bounded by the corresponding geometric weight. -/
theorem interval_dyadic_layer (m : ℕ) (hm : 0 < m) (hmp : m ≤ p)
    (η : ZMod p) (hη : η ≠ 0) :
    ∃ l ∈ Finset.range (m+1), η.valMinAbs.natAbs ≤ 2^l*p/m ∧
      ‖ZMod.dft (finiteIndicator (initialInterval m)) η‖^2 ≤ (m : ℝ)^2/(4 : ℝ)^l := by
  have hex : ∃ l : ℕ, η.valMinAbs.natAbs ≤ 2^l*p/m :=
    ⟨m,valMinAbs_le_last_cutoff m hm η⟩
  let l := Nat.find hex
  have hl : l ≤ m := Nat.find_min' hex (valMinAbs_le_last_cutoff m hm η)
  refine ⟨l,Finset.mem_range.mpr (by omega),Nat.find_spec hex,?_⟩
  cases he : l with
  | zero => simpa only [he,pow_zero,div_one] using dft_initialInterval_sq_le_length m hmp η
  | succ n =>
    have hn : ¬η.valMinAbs.natAbs ≤ 2^n*p/m := Nat.find_min hex (by dsimp only [l] at he; omega)
    have hnat : 2^n*p < η.valMinAbs.natAbs*m :=
      (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_of_not_ge hn)
    have hr : (2 : ℝ)^n*(p : ℝ) < |(η.valMinAbs : ℝ)| *(m : ℝ) := by
      have hc : ((2^n*p : ℕ) : ℝ) < ((η.valMinAbs.natAbs*m : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs] using hc
    have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
    have hma : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hpow : (0 : ℝ) < 2^n := by positivity
    have ha : 0 < |(η.valMinAbs : ℝ)| := by
      have hz : η.valMinAbs ≠ 0 := fun h => hη ((ZMod.valMinAbs_eq_zero η).mp h)
      exact abs_pos.mpr (by exact_mod_cast hz)
    have hs : ((2 : ℝ)^n*(p : ℝ))^2 ≤ (|(η.valMinAbs : ℝ)| *(m : ℝ))^2 :=
      pow_le_pow_left₀ (by positivity) hr.le 2
    calc
      _ ≤ (p : ℝ)^2/(4*|(η.valMinAbs : ℝ)|^2) := dft_initialInterval_sq_le_decay m hmp η hη
      _ ≤ (m : ℝ)^2/(4 : ℝ)^(n+1) := by
        rw [pow_succ (4 : ℝ) n]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have hpowers : ((2 : ℝ)^n)^2 = (4 : ℝ)^n := by rw [← pow_mul,pow_mul']; norm_num
        rw [mul_pow,mul_pow,hpowers] at hs
        nlinarith

/-- Summing the interval Fourier coefficients over short inverse dilations
has a subpolynomial loss, uniformly in the modulus and interval length.
The only hypotheses are the modular product identities. -/
theorem interval_inverse_dilation_fourier_sum (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (m : ℕ), 0 < m → m ≤ q →
      ∀ (ξ : ZMod q), ξ ≠ 0 → ∀ η : ℕ → ZMod q,
      (∀ j ∈ Finset.Icc 1 m, (j : ZMod q)*η j = ξ) →
      ∑ j ∈ Finset.Icc 1 m,
        ‖ZMod.dft (finiteIndicator (initialInterval m)) (η j)‖^2 ≤
          C*(q : ℝ)^ε*(m : ℝ)^2 := by
  obtain ⟨D,hD,hcount⟩ := nearMultipliers_scaled_rpow ε hε
  let r : ℝ := 2^(ε-1)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨D/(1-r),by positivity,?_⟩
  intro q hq m hm hmq ξ hξ η hprod
  let S : ℕ → Finset ℕ := fun l => nearMultipliers m (2^l*q/m) ξ
  have hcover (j : ℕ) (hj : j ∈ Finset.Icc 1 m) :
      ∃ l ∈ Finset.range (m+1), j ∈ S l ∧
        ‖ZMod.dft (finiteIndicator (initialInterval m)) (η j)‖^2 ≤ (m : ℝ)^2/(4 : ℝ)^l := by
    have hη : η j ≠ 0 := by intro hz; have he := hprod j hj; rw [hz,mul_zero] at he; exact hξ he.symm
    obtain ⟨l,hl,ha,hf⟩ := interval_dyadic_layer m hm hmq (η j) hη
    exact ⟨l,hl,Finset.mem_filter.mpr ⟨hj,⟨(η j).valMinAbs,ha,by
      rw [ZMod.coe_valMinAbs]; exact hprod j hj⟩⟩,hf⟩
  have hpowers (l : ℕ) : ((2 : ℝ)^l)^(1+ε)/(4 : ℝ)^l = r^l := by
    rw [← Real.rpow_pow_comm (by norm_num),← div_pow]
    congr 1
    dsimp only [r]
    rw [show ε-1 = (1+ε)-2 by ring,Real.rpow_sub (by norm_num),Real.rpow_two]
    norm_num
  calc
    _ ≤ ∑ l ∈ Finset.range (m+1), ((S l).card : ℝ)*((m : ℝ)^2/(4 : ℝ)^l) :=
      finite_layer_sum_le (Finset.Icc 1 m) (m+1) S _ _ (fun l => by positivity) hcover
    _ ≤ ∑ l ∈ Finset.range (m+1), D*(q : ℝ)^ε*((2^l : ℕ) : ℝ)^(1+ε)*((m : ℝ)^2/(4 : ℝ)^l) := by
      apply Finset.sum_le_sum
      intro l hl
      exact mul_le_mul_of_nonneg_right (hcount q m (2^l) (by exact Nat.one_le_pow _ _ (by decide)) ξ hξ)
        (by positivity)
    _ = (D*(q : ℝ)^ε*(m : ℝ)^2)*∑ l ∈ Finset.range (m+1), r^l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      push_cast
      rw [show D*(q : ℝ)^ε*((2 : ℝ)^l)^(1+ε)*((m : ℝ)^2/(4 : ℝ)^l) =
        (D*(q : ℝ)^ε*(m : ℝ)^2)*(((2 : ℝ)^l)^(1+ε)/(4 : ℝ)^l) by ring,hpowers]
    _ ≤ (D*(q : ℝ)^ε*(m : ℝ)^2)*(1/(1-r)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hs := geom_sum_Ico_le_of_lt_one (m := 0) (n := m+1) hr.le hr1
      simpa only [Nat.Ico_zero_eq_range,pow_zero] using hs
    _ = _ := by ring

end SumDifference.Homogenization
