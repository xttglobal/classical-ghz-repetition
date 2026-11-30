/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import SumDifference.HomogenizationParameters

noncomputable section
open scoped Classical Topology
open Filter
namespace SumDifference.Homogenization

theorem box_parameters_eventually (γ δ C : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hδ : δ < 1-γ) (hC : 1 ≤ C) (P₀ : ℕ) :
    ∃ P : ℕ, P₀ ≤ P ∧ ∀ p : ℕ, P ≤ p →
      ∃ m : ℕ, 0 < m ∧ m+1 < p ∧ (p : ℝ)^(1-γ) ≤ (m : ℝ) ∧
        Real.log (m : ℝ) ≤ (1-γ)*Real.log (p : ℝ)+Real.log 2 ∧
        C*((m : ℝ)+1) < (p : ℝ) ∧
        (1 : ℝ) < (m : ℝ)/(1280*(p : ℝ)^δ) := by
  have htγ : Tendsto (fun p : ℕ => (p : ℝ)^γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have htδ : Tendsto (fun p : ℕ => (p : ℝ)^(1-γ-δ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1-γ-δ)).comp tendsto_natCast_atTop_atTop
  obtain ⟨P₁,hP₁⟩ := eventually_atTop.mp (htγ.eventually (eventually_gt_atTop (3*C)))
  obtain ⟨P₂,hP₂⟩ := eventually_atTop.mp (htδ.eventually (eventually_gt_atTop (1280 : ℝ)))
  refine ⟨max P₀ (max 1 (max P₁ P₂)),le_max_left _ _,?_⟩
  intro p hp
  have hp1 : 1 ≤ p := by omega
  have hpR1 : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hpR : (0 : ℝ) < p := by linarith
  have hγp : 3*C < (p : ℝ)^γ := hP₁ p (by omega)
  have hδp : 1280 < (p : ℝ)^(1-γ-δ) := hP₂ p (by omega)
  let x : ℝ := (p : ℝ)^(1-γ)
  let m : ℕ := ⌈x⌉₊
  have hx : 0 < x := by dsimp only [x]; positivity
  have hx1 : 1 ≤ x := Real.one_le_rpow hpR1 (by linarith)
  have hm : 0 < m := Nat.ceil_pos.mpr hx
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hxm : x ≤ (m : ℝ) := Nat.le_ceil x
  have hmx : (m : ℝ) < x+1 := Nat.ceil_lt_add_one hx.le
  have hm2x : (m : ℝ) ≤ 2*x := by linarith
  have hm3x : (m : ℝ)+1 ≤ 3*x := by linarith
  have hprod : (p : ℝ)^γ*x = p := by
    dsimp only [x]
    rw [← Real.rpow_add hpR,show γ+(1-γ) = 1 by ring,Real.rpow_one]
  have hsize : C*((m : ℝ)+1) < (p : ℝ) := by
    calc
      _ ≤ C*(3*x) := mul_le_mul_of_nonneg_left hm3x (by linarith)
      _ = (3*C)*x := by ring
      _ < (p : ℝ)^γ*x := mul_lt_mul_of_pos_right hγp hx
      _ = _ := hprod
  have hmpR : (m : ℝ)+1 < (p : ℝ) :=
    lt_of_le_of_lt (by nlinarith [mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ (m : ℝ)+1)]) hsize
  have hmp : m+1 < p := by exact_mod_cast hmpR
  have hlog : Real.log (m : ℝ) ≤ (1-γ)*Real.log (p : ℝ)+Real.log 2 := by
    have h := Real.log_le_log hmR hm2x
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne',Real.log_rpow hpR] at h
    linarith
  have hxsplit : x = (p : ℝ)^(1-γ-δ)*(p : ℝ)^δ := by
    dsimp only [x]
    rw [← Real.rpow_add hpR]
    congr 1
    ring
  have houtput : (1 : ℝ) < (m : ℝ)/(1280*(p : ℝ)^δ) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    have hmul := mul_lt_mul_of_pos_right hδp (Real.rpow_pos_of_pos hpR δ)
    rw [← hxsplit] at hmul
    nlinarith
  exact ⟨m,hm,hmp,hxm,hlog,hsize,houtput⟩

theorem homogenization_strict_margin_separated (β C M Y : ℝ) (hβ : 1 < β)
    (hC : 0 < C) (hCM : C ≤ M) (hMY : M < Y)
    (hfail : 0 < Y+(β-1)*C-β*M) :
    ∃ γ δ ε : ℝ, 0 < γ ∧ γ < C/Y ∧ γ < 1 ∧
      0 < δ ∧ δ < 1-γ ∧ δ < 1/6 ∧ 0 < ε ∧ ε < Y ∧ C+ε < Y-ε ∧
      0 < C-ε-γ*(Y+ε) ∧
      0 < (1+(β-1)*γ-(β+1)*δ)*(Y-ε)-β*(M+ε) := by
  obtain ⟨γ,δ,ε,hγ,hγC,hγ1,hδ,hδγ,hδ6,hε,hεY,hfiber,hfinal⟩ :=
    homogenization_strict_margin β C M Y hβ hC hCM hMY hfail
  let ε' : ℝ := min ε ((Y-C)/3)
  have hCY : C < Y := hCM.trans_lt hMY
  have hε' : 0 < ε' := lt_min hε (by positivity)
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hε'sep : ε' ≤ (Y-C)/3 := min_le_right _ _
  have hsep : C+ε' < Y-ε' := by linarith
  let k : ℝ := 1+(β-1)*γ-(β+1)*δ
  have hk : 0 < k := by
    have hMYε : 0 < M+ε := by linarith
    have hβM : 0 < β*(M+ε) := mul_pos (by linarith) hMYε
    have hYε : 0 < Y-ε := by linarith
    change 0 < k*(Y-ε)-β*(M+ε) at hfinal
    nlinarith
  refine ⟨γ,δ,ε',hγ,hγC,hγ1,hδ,hδγ,hδ6,hε',hε'ε.trans_lt hεY,hsep,?_,?_⟩
  · have hgain := mul_nonneg (by linarith : 0 ≤ 1+γ) (sub_nonneg.mpr hε'ε)
    nlinarith
  · have hgain := mul_nonneg (by linarith : 0 ≤ k+β) (sub_nonneg.mpr hε'ε)
    change 0 < k*(Y-ε')-β*(M+ε')
    change 0 < k*(Y-ε)-β*(M+ε) at hfinal
    nlinarith

theorem entropy_prime_parameters (C Y γ ε : ℝ) (P : ℕ) (hP : 0 < P)
    (hγ : 0 < γ) (hεY : ε < Y) (hsep : C+ε < Y-ε)
    (hgap : 0 < C-ε-γ*(Y+ε)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < N ∧
      ∀ κ F p : ℕ, 0 < κ → 0 < F → 0 < p →
      (C-ε)*(N : ℝ) ≤ Real.log (κ : ℝ) →
      Real.log (κ : ℝ) ≤ (C+ε)*(N : ℝ) →
      (Y-ε)*(N : ℝ) ≤ Real.log (F : ℝ) →
      Real.log (F : ℝ) ≤ (Y+ε)*(N : ℝ) → F ≤ p → p ≤ 40*F →
      κ ≤ F ∧ P ≤ p ∧ 2*(p : ℝ)^γ ≤ (κ : ℝ) := by
  have hY : 0 < Y-ε := by linarith
  let gap : ℝ := C-ε-γ*(Y+ε)
  have hgap' : 0 < gap := hgap
  obtain ⟨N₁,hN₁⟩ := exists_nat_gt
    (max ((Real.log (P : ℝ)+1)/(Y-ε)) ((Real.log 2+γ*Real.log 40+1)/gap))
  refine ⟨max 1 N₁,?_⟩
  intro N hN
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hN₁R : (N₁ : ℝ) ≤ N := by exact_mod_cast (show N₁ ≤ N by omega)
  have hthreshold := hN₁.trans_le hN₁R
  have hgrowthY : Real.log (P : ℝ)+1 < (Y-ε)*(N : ℝ) := by
    have h := (le_max_left _ _).trans_lt hthreshold
    have h' := (div_lt_iff₀ hY).mp h
    simpa only [mul_comm] using h'
  have hgrowthC : Real.log 2+γ*Real.log 40+1 < gap*(N : ℝ) := by
    have h := (le_max_right _ _).trans_lt hthreshold
    have h' := (div_lt_iff₀ hgap').mp h
    simpa only [mul_comm] using h'
  refine ⟨hNpos,?_⟩
  intro κ F p hκ hF hp hκlo hκhi hFlo hFhi hFp hpF
  have hκR : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hFR : (0 : ℝ) < F := by exact_mod_cast hF
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hlogκF : Real.log (κ : ℝ) < Real.log (F : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hsep hNR
    linarith
  have hκF : κ ≤ F := by
    have h := (Real.log_lt_log_iff hκR hFR).mp hlogκF
    exact_mod_cast h.le
  have hlogFp : Real.log (F : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log hFR (by exact_mod_cast hFp)
  have hlogPp : Real.log (P : ℝ) < Real.log (p : ℝ) := by linarith
  have hPp : P ≤ p := by
    have h := (Real.log_lt_log_iff hPR hpR).mp hlogPp
    exact_mod_cast h.le
  have hlogpF : Real.log (p : ℝ) ≤ Real.log 40+Real.log (F : ℝ) := by
    have h := Real.log_le_log hpR (show (p : ℝ) ≤ 40*(F : ℝ) by exact_mod_cast hpF)
    rwa [Real.log_mul (by norm_num : (40 : ℝ) ≠ 0) hFR.ne'] at h
  have hlogp : Real.log (p : ℝ) ≤ Real.log 40+(Y+ε)*(N : ℝ) := by linarith
  have hlogfiber : Real.log (2*(p : ℝ)^γ) < Real.log (κ : ℝ) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),Real.log_rpow hpR]
    have hscale := mul_le_mul_of_nonneg_left hlogp hγ.le
    dsimp only [gap] at hgrowthC
    nlinarith
  have hfiber : 2*(p : ℝ)^γ ≤ (κ : ℝ) :=
    ((Real.log_lt_log_iff (by positivity) hκR).mp hlogfiber).le
  exact ⟨hκF,hPp,hfiber⟩

end SumDifference.Homogenization
