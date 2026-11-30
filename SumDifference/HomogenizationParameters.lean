/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

noncomputable section
open scoped Classical
namespace SumDifference.Homogenization

theorem homogenization_strict_margin (β C M Y : ℝ) (hβ : 1 < β)
    (hC : 0 < C) (hCM : C ≤ M) (hMY : M < Y)
    (hfail : 0 < Y+(β-1)*C-β*M) :
    ∃ γ δ ε : ℝ, 0 < γ ∧ γ < C/Y ∧ γ < 1 ∧
      0 < δ ∧ δ < 1-γ ∧ δ < 1/6 ∧ 0 < ε ∧ ε < Y ∧
      0 < C-ε-γ*(Y+ε) ∧
      0 < (1+(β-1)*γ-(β+1)*δ)*(Y-ε)-β*(M+ε) := by
  have hM : 0 < M := hC.trans_le hCM
  have hY : 0 < Y := hM.trans hMY
  have hCY : C < Y := hCM.trans_lt hMY
  have hden : 0 < (β-1)*Y := mul_pos (sub_pos.mpr hβ) hY
  let L : ℝ := (β*M-Y)/((β-1)*Y)
  have hL : L < C/Y := by
    apply (div_lt_iff₀ hden).mpr
    have he : C/Y*((β-1)*Y) = (β-1)*C := by field_simp <;> ring
    rw [he]
    linarith
  have hupper : max 0 L < C/Y := max_lt_iff.mpr ⟨div_pos hC hY,hL⟩
  obtain ⟨γ,hγlo,hγ⟩ := exists_between hupper
  have hγ0 : 0 < γ := lt_of_le_of_lt (le_max_left _ _) hγlo
  have hLγ : L < γ := lt_of_le_of_lt (le_max_right _ _) hγlo
  have hγ1 : γ < 1 := hγ.trans ((div_lt_iff₀ hY).mpr (by simpa using hCY))
  have hgap : 0 < C-γ*Y := by have h := (lt_div_iff₀ hY).mp hγ; linarith
  let A : ℝ := (1+(β-1)*γ)*Y-β*M
  have hA : 0 < A := by
    have h := (div_lt_iff₀ hden).mp hLγ
    dsimp only [A]
    nlinarith
  have hdmax : 0 < min (1-γ) (min (1/6 : ℝ) (A/(2*(β+1)*Y))) := by positivity
  obtain ⟨δ,hδ0,hδmax⟩ := exists_between hdmax
  have hδγ : δ < 1-γ := hδmax.trans_le (min_le_left _ _)
  have hδ6 : δ < 1/6 := (hδmax.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hδA : δ < A/(2*(β+1)*Y) :=
    (hδmax.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  let k : ℝ := 1+(β-1)*γ-(β+1)*δ
  have hAk : 0 < k*Y-β*M := by
    have h := (lt_div_iff₀ (show 0 < 2*(β+1)*Y by positivity)).mp hδA
    dsimp only [A,k] at *
    nlinarith
  have hk : 0 < k := by nlinarith [mul_pos (show 0 < β by linarith) hM]
  have hemax : 0 < min Y (min ((C-γ*Y)/(1+γ)) ((k*Y-β*M)/(k+β))) := by positivity
  obtain ⟨ε,hε0,hεmax⟩ := exists_between hemax
  have hεY : ε < Y := hεmax.trans_le (min_le_left _ _)
  have hεC : ε < (C-γ*Y)/(1+γ) :=
    (hεmax.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hεk : ε < (k*Y-β*M)/(k+β) :=
    (hεmax.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  refine ⟨γ,δ,ε,hγ0,hγ,hγ1,hδ0,hδγ,hδ6,hε0,hεY,?_,?_⟩
  · have h := (lt_div_iff₀ (show 0 < 1+γ by positivity)).mp hεC
    nlinarith
  · have h := (lt_div_iff₀ (show 0 < k+β by positivity)).mp hεk
    change 0 < k*(Y-ε)-β*(M+ε)
    nlinarith

theorem box_log_rate_combine (β γ δ L T M n cₘ cₒ cᵢ : ℝ)
    (hβ : 1 ≤ β) (hT : T ≤ (1-γ)*L+cₘ)
    (hbox : T-δ*L-cₒ ≤ β*(T+(δ-1)*L+M*n+cᵢ)) :
    (1+(β-1)*γ-(β+1)*δ)*L ≤
      β*M*n+cₒ+β*cᵢ+(β-1)*cₘ := by
  have hscale := mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr hβ)
  nlinarith

theorem box_entropy_rate_bound (β γ δ L T M Y ε n cₘ cₒ cᵢ : ℝ)
    (hβ : 1 ≤ β) (hT : T ≤ (1-γ)*L+cₘ)
    (hk : 0 ≤ 1+(β-1)*γ-(β+1)*δ)
    (hL : (Y-ε)*n ≤ L)
    (hbox : T-δ*L-cₒ ≤ β*(T+(δ-1)*L+(M+ε)*n+cᵢ)) :
    ((1+(β-1)*γ-(β+1)*δ)*(Y-ε)-β*(M+ε))*n ≤
      cₒ+β*cᵢ+(β-1)*cₘ := by
  have h := box_log_rate_combine β γ δ L T (M+ε) n cₘ cₒ cᵢ hβ hT hbox
  have hscale := mul_le_mul_of_nonneg_left hL hk
  nlinarith

theorem no_arbitrarily_large_positive_rate (k c : ℝ) (hk : 0 < k)
    (h : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ k*(n : ℝ) ≤ c) : False := by
  obtain ⟨N,hN⟩ := exists_nat_gt (c/k)
  obtain ⟨n,hn,hbound⟩ := h N
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hprod : c < k*(N : ℝ) := by
    have hdiv := (div_lt_iff₀ hk).mp hN
    simpa only [mul_comm] using hdiv
  have hmono := mul_le_mul_of_nonneg_left hnR hk.le
  linarith

end SumDifference.Homogenization
