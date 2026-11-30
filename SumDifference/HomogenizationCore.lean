/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.HomogenizationScales
import SumDifference.IntegerBoxSelection
import SumDifference.BoxEntropy
import SumDifference.FiniteSetApproximation
import SumDifference.ModularEmbedding
import SumDifference.HomogeneousElementary

noncomputable section
open scoped BigOperators Classical Topology
open Foundations.Entropy Foundations.Entropy.FiniteLaw
namespace SumDifference.Homogenization

theorem integerRow_slope_image_card (G : Finset (ℤ × ℤ)) (r : ℚ) :
    (G.image (fun z => (z.1 : ℚ)+r*(z.2 : ℚ))).card =
      (G.image (fun z => (r.den : ℤ)*z.1+r.num*z.2)).card := by
  have h := rationalizeIntegerSet_slope_card G r
  simpa only [rationalizeIntegerSet,Finset.image_image,projection,Function.comp_def] using h

theorem fiber_product_of_power_bounds (p m κ f : ℕ) (hp : 0 < p) (γ : ℝ)
    (hκ : 2*(p : ℝ)^γ ≤ (κ : ℝ)) (hf : κ ≤ 2*f)
    (hm : (p : ℝ)^(1-γ) ≤ (m : ℝ)) : p ≤ f*m := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hfR : (κ : ℝ) ≤ 2*(f : ℝ) := by exact_mod_cast hf
  have hflower : (p : ℝ)^γ ≤ (f : ℝ) := by linarith
  have hprod := mul_le_mul hflower hm
    (Real.rpow_nonneg hpR.le (1-γ)) (Nat.cast_nonneg f)
  have hpower : (p : ℝ)^γ*(p : ℝ)^(1-γ) = (p : ℝ) := by
    rw [← Real.rpow_add hpR,show γ+(1-γ) = 1 by ring,Real.rpow_one]
  rw [hpower] at hprod
  exact_mod_cast hprod

/-- Full ordinary-to-homogeneous implication (Lemma 1.6 of
the companion paper *Lower bounds for sum–difference exponents*),
with the finite-set, modular, Fourier and box ingredients proved in the
imported modules. -/
theorem ordinary_implies_homogeneous_finite_slopes (R : Finset ℚ)
    (hR : ValidSlopeSystem (R.image (fun r : ℚ => (r : Slope))) ⊤)
    (β : ℝ) (hb : OrdinaryAdmissible (R.image (fun r : ℚ => (r : Slope))) ⊤ β)
    (law : FiniteLaw (ℚ × ℚ)) :
    entropy (FiniteLaw.snd law)+(β-1)*condEntropy law ≤
      β*maxInputEntropy (R.image (fun r : ℚ => (r : Slope))) law := by
  let T := R.image (fun r : ℚ => (r : Slope))
  let C := condEntropy law
  let Y := entropy (FiniteLaw.snd law)
  let M := maxInputEntropy T law
  have hβge : 1 ≤ β := ordinaryAdmissible_ge_one T ⊤ hR.1 β hb
  by_cases heasy : condEntropy law = 0 ∨ entropy (FiniteLaw.snd law) ≤ maxInputEntropy T law ∨
      β ≤ 1 ∨ 2 ≤ β
  · have h := homogeneous_easy_cases T hR β hb law heasy
    have hj := chain_rule law
    nlinarith
  have hC : 0 < C := by
    have hn : condEntropy law ≠ 0 := fun h => heasy (Or.inl h)
    exact lt_of_le_of_ne (condEntropy_nonneg law) (Ne.symm hn)
  have hCM : C ≤ M := conditional_le_max_finite_slopes T hR law
  have hMY : M < Y := lt_of_not_ge (fun h => heasy (Or.inr (Or.inl h)))
  have hβ : 1 < β := lt_of_not_ge (fun h => heasy (Or.inr (Or.inr (Or.inl h))))
  by_contra hnot
  have hfail : 0 < Y+(β-1)*C-β*M := by
    have h := lt_of_not_ge hnot
    change β*M < Y+(β-1)*C at h
    linarith
  obtain ⟨γ,δ,ε,hγ,hγC,hγ1,hδ,hδγ,hδ6,hε,hεY,hsep,hfiber,hfinal⟩ :=
    homogenization_strict_margin_separated β C M Y hβ hC hCM hMY hfail
  have hδ1 : δ < 1 := by linarith
  have hRnonempty : R.Nonempty := by
    apply Finset.card_pos.mp
    have hc := Finset.card_image_le (s := R) (f := fun r : ℚ => (r : Slope))
    have htwo := hR.1
    omega
  let a : ℚ → ℤ := fun r => r.den
  let b : ℚ → ℤ := fun r => r.num
  let A : ℕ := max 1 (R.sup (fun r => r.den+r.num.natAbs))
  let Q : ℕ := max 1 (R.sup (fun r => 2*(r.den+r.num.natAbs+1)+1))
  let K : ℝ := 2560*integerRowBudget R a b*(Q : ℝ)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hK : 0 < K := by
    have hbudget := integerRowBudget_pos R hRnonempty a b
    have hQ : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
    dsimp only [K]
    positivity
  have hArow (r : ℚ) (hr : r ∈ R) : r.den+r.num.natAbs ≤ A :=
    (Finset.le_sup (f := fun q : ℚ => q.den+q.num.natAbs) hr).trans (le_max_right _ _)
  have hQrow (r : ℚ) (hr : r ∈ R) : 2*(r.den+r.num.natAbs+1)+1 ≤ Q :=
    (Finset.le_sup (f := fun q : ℚ => 2*(q.den+q.num.natAbs+1)+1) hr).trans (le_max_right _ _)
  obtain ⟨P₁,hP₁⟩ := progression_integer_box_selection δ hδ hδ1
  obtain ⟨P,hP,hparams⟩ := box_parameters_eventually γ δ (A : ℝ) hγ hγ1 hδγ
    (by exact_mod_cast hA1) (max 320 P₁)
  have hPpos : 0 < P := by omega
  obtain ⟨N₀,hN₀⟩ := entropy_prime_parameters C Y γ ε P hPpos hγ hεY hsep hfiber
  let k : ℝ := 1+(β-1)*γ-(β+1)*δ
  have hk : 0 < k := by
    have hMε : 0 < M+ε := by linarith
    have hβM : 0 < β*(M+ε) := mul_pos (by linarith) hMε
    have hYε : 0 < Y-ε := by linarith
    change 0 < k*(Y-ε)-β*(M+ε) at hfinal
    nlinarith
  apply no_arbitrarily_large_positive_rate
    (k*(Y-ε)-β*(M+ε)) (Real.log 1280+β*Real.log K+(β-1)*Real.log 2) hfinal
  intro Nstart
  obtain ⟨N,G,κ,hNstart,hNpos,hG,hκ,hUniform,hproduct,hjoint,hYerr,hκerr,hrowerr⟩ :=
    rationalSets_entropy_approximation law R ε hε (max N₀ Nstart)
  have hN₀N : N₀ ≤ N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  let F := (G.image Prod.snd).card
  have hF : 0 < F := Finset.card_pos.mpr (hG.image Prod.snd)
  have hκR : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hFR : (0 : ℝ) < F := by exact_mod_cast hF
  have hκlo : (C-ε)*(N : ℝ) ≤ Real.log (κ : ℝ) := by
    have h := (abs_lt.mp hκerr).1
    apply le_of_lt ((lt_div_iff₀ hNR).mp (by dsimp only [C]; linarith))
  have hκhi : Real.log (κ : ℝ) ≤ (C+ε)*(N : ℝ) := by
    have h := (abs_lt.mp hκerr).2
    apply le_of_lt ((div_lt_iff₀ hNR).mp (by dsimp only [C]; linarith))
  have hFlo : (Y-ε)*(N : ℝ) ≤ Real.log (F : ℝ) := by
    have h := (abs_lt.mp hYerr).1
    apply le_of_lt ((lt_div_iff₀ hNR).mp (by dsimp only [Y,F]; linarith))
  have hFhi : Real.log (F : ℝ) ≤ (Y+ε)*(N : ℝ) := by
    have h := (abs_lt.mp hYerr).2
    apply le_of_lt ((div_lt_iff₀ hNR).mp (by dsimp only [Y,F]; linarith))
  have hκF : κ ≤ F := by
    have hmul := mul_lt_mul_of_pos_right hsep hNR
    have hlog : Real.log (κ : ℝ) < Real.log (F : ℝ) := by linarith
    have hlt := (Real.log_lt_log_iff hκR hFR).mp hlog
    exact_mod_cast hlt.le
  obtain ⟨p,H,hprime,hplo,hphi,hH,hvertices,hvertical,hfibers,hmodrows⟩ :=
    exists_regular_prime_embedding G κ hG hκ (by simpa only [verticalFiber] using hUniform) hκF
  letI : Fact p.Prime := ⟨hprime⟩
  have hp : 0 < p := hprime.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hFp : F ≤ p := by dsimp only [F]; omega
  obtain ⟨_,hPp,hκpower⟩ := (hN₀ N hN₀N).2 κ F p hκ hF hp hκlo hκhi hFlo hFhi hFp hphi
  obtain ⟨m,hm,hmp,hmPower,hlogm,hsizeA,hlarge⟩ := hparams p hPp
  have hAp : A < p := by
    have hAR : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
    have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (m : ℝ)+1 by have hm0 := Nat.cast_nonneg (α := ℝ) m; linarith) hAR.le
    have hlt : (A : ℝ) < p := by nlinarith
    exact_mod_cast hlt
  have hcast (r : ℚ) (hr : r ∈ R) : (a r : ZMod p) ≠ 0 := by
    dsimp only [a]
    rw [Int.cast_natCast]
    apply short_index_ne_zero hAp r.den
    exact Finset.mem_Icc.mpr ⟨r.den_pos,(Nat.le_add_right _ _).trans (hArow r hr)⟩
  have hsize (r : ℚ) (hr : r ∈ R) : (|a r| + |b r|)*((m+1 : ℕ) : ℤ) < p := by
    have hsum : ((r.den+r.num.natAbs : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hArow r hr
    have hmul := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ (m : ℝ)+1)
    have hlt : ((r.den : ℤ)+(r.num.natAbs : ℤ))*((m+1 : ℕ) : ℤ) < p := by
      exact_mod_cast hmul.trans_lt hsizeA
    simpa only [a,b,abs_of_nonneg (Int.natCast_nonneg _),Int.natCast_natAbs] using hlt
  have hHdense : p ≤ 160*(H.image Prod.snd).card := by omega
  have hHmass (y : ZMod p) (hy : y ∈ (H.image Prod.snd).erase 0) :
      p ≤ (H.filter (fun z => z.2 = y)).card*m := by
    have hf := (hfibers y (Finset.mem_erase.mp hy).2).1
    exact fiber_product_of_power_bounds p m κ _ hp γ hκpower hf hmPower
  obtain ⟨S,hS,hout,hSrows⟩ := hP₁ p (by omega) (by omega) m hm hmp hlarge H hH
    hHdense hHmass R hRnonempty a b hcast hsize
  have hGrow (r : ℚ) (hr : r ∈ R) :
      Real.log ((G.image (fun z => (r.den : ℤ)*z.1+r.num*z.2)).card : ℝ) ≤
        (M+ε)*(N : ℝ) := by
    have h := (abs_lt.mp (hrowerr r hr)).2
    rw [integerRow_slope_image_card] at h
    have hmax := projEntropy_le_max T law (Finset.mem_image.mpr ⟨r,hr,rfl⟩)
    apply le_of_lt ((div_lt_iff₀ hNR).mp (by dsimp only [M]; linarith))
  have hSbound (r : ℚ) (hr : r ∈ R) :
      ((S.image (fun q => (r.den : ℤ)*q.1+r.num*q.2)).card : ℝ) ≤
        K*(m : ℝ)*(p : ℝ)^(δ-1)*
          ((G.image (fun q => (r.den : ℤ)*q.1+r.num*q.2)).card : ℝ) := by
    have hmod := hmodrows (r.den : ℤ) r.num
    have heq : modularRow p (r.den : ℤ) r.num =
        (fun q : ZMod p × ZMod p => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2) := by
      funext q
      simp only [modularRow,a,b]
    rw [heq] at hmod
    have hmodR : ((H.image (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card : ℝ) ≤
        ((G.image (fun q => (r.den : ℤ)*q.1+r.num*q.2)).card : ℝ)*
          ((2*(r.den+r.num.natAbs+1)+1 : ℕ) : ℝ) := by
      have h : ((H.image (fun q => (a r : ZMod p)*q.1+(b r : ZMod p)*q.2)).card : ℝ) ≤
        (((G.image (fun q => (r.den : ℤ)*q.1+r.num*q.2)).card*
          (2*((r.den : ℤ).natAbs+r.num.natAbs+1)+1) : ℕ) : ℝ) := by exact_mod_cast hmod
      simpa only [Int.natAbs_natCast,Nat.cast_mul] using h
    have hfactor : ((2*(r.den+r.num.natAbs+1)+1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQrow r hr
    have hGfactor := mul_le_mul_of_nonneg_left hfactor
      (Nat.cast_nonneg (G.image (fun q => (r.den : ℤ)*q.1+r.num*q.2)).card)
    have hnonneg : 0 ≤ 2560*integerRowBudget R a b*(m : ℝ)*(p : ℝ)^(δ-1) := by
      have hbudget := integerRowBudget_pos R hRnonempty a b
      positivity
    calc
      _ ≤ _ := hSrows r hr
      _ ≤ (2560*integerRowBudget R a b*(m : ℝ)*(p : ℝ)^(δ-1))*
          (((G.image (fun q => (r.den : ℤ)*q.1+r.num*q.2)).card : ℝ)*(Q : ℝ)) :=
        mul_le_mul_of_nonneg_left (hmodR.trans hGfactor) hnonneg
      _ = _ := by dsimp only [K]; ring
  have hbox := ordinary_box_log_bound R hR β hb G S hG hS p m hp hm δ K
    ((M+ε)*(N : ℝ)) hK hout hSbound hGrow
  have hlogp : (Y-ε)*(N : ℝ) ≤ Real.log (p : ℝ) :=
    hFlo.trans (Real.log_le_log hFR (by exact_mod_cast hFp))
  have hrate := box_entropy_rate_bound β γ δ (Real.log (p : ℝ)) (Real.log (m : ℝ)) M Y ε
    (N : ℝ) (Real.log 2) (Real.log 1280) (Real.log K) hβge hlogm hk.le hlogp hbox
  exact ⟨N,by omega,hrate⟩

end SumDifference.Homogenization
