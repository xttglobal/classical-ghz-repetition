/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.IntegerWordEncoding
import Foundations.Entropy.RationalPair

noncomputable section
open scoped BigOperators Classical Topology
open Filter Foundations.Entropy
namespace SumDifference.Homogenization

/-- The exact common projection-fiber cardinality of a word orbit. -/
def wordFiberCard {α β : Type*} {N : ℕ} (w : Fin N → α) (h : α → β) : ℕ :=
  ((wordOrbit N w).filter (fun v => h ∘ v = h ∘ w)).card

theorem wordFiberCard_pos {α β : Type*} {N : ℕ} (w : Fin N → α) (h : α → β) :
    0 < wordFiberCard w h := (wordOrbit_fiber_nonempty N w h).card_pos

theorem wordFiberCard_log {α β : Type*} {N : ℕ} (w : Fin N → α) (h : α → β) :
    Real.log (wordFiberCard w h : ℝ) =
      Real.log ((wordOrbit N w).card : ℝ)-Real.log ((wordOrbit N (h ∘ w)).card : ℝ) := by
  have hj := wordOrbit_card_fiber_product N w h
  have hp : ((wordOrbit N (h ∘ w)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨h ∘ w,wordOrbit_self_mem N (h ∘ w)⟩).ne'
  have hf : (wordFiberCard w h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (wordFiberCard_pos w h).ne'
  have he : ((wordOrbit N w).card : ℝ) =
      ((wordOrbit N (h ∘ w)).card : ℝ)*(wordFiberCard w h : ℝ) := by exact_mod_cast hj
  rw [he,Real.log_mul hp hf]
  ring

/-- Finite lattice sets with simultaneous entropy rates and exactly
uniform nonempty fibers for every row in a prescribed finite rational family. -/
theorem finiteIntegerSets_entropy_sequence (p : FiniteLaw (ℤ × ℤ))
    (R : Finset (ℚ × ℚ)) :
    ∃ (G : ℕ → Finset (ℤ × ℤ)) (κ : ℕ → (ℚ × ℚ) → ℕ),
      (∀ n, (G n).Nonempty ∧ ∀ r ∈ encodingRows R,
        0 < κ n r ∧
        (∀ b ∈ (G n).image (rationalRow r),
          ((G n).filter (fun z => rationalRow r z = b)).card = κ n r) ∧
        (G n).card = ((G n).image (rationalRow r)).card * κ n r) ∧
      Tendsto (fun n => Real.log ((G n).card : ℝ)/((n : ℝ)+1)) atTop (𝓝 (entropy p)) ∧
      ∀ r ∈ encodingRows R,
        Tendsto (fun n => Real.log (((G n).image (rationalRow r)).card : ℝ)/((n : ℝ)+1))
          atTop (𝓝 (entropy (FiniteLaw.map (rationalRow r) p))) ∧
        Tendsto (fun n => Real.log (κ n r : ℝ)/((n : ℝ)+1))
          atTop (𝓝 (entropy p-entropy (FiniteLaw.map (rationalRow r) p))) := by
  obtain ⟨w,hj,hproj⟩ := finiteWords_entropy_sequence p
  choose G hnon hcard hrows using fun n => exists_encodedWordSet_uniform R (w n)
  let κ : ℕ → (ℚ × ℚ) → ℕ := fun n r => wordFiberCard (w n) (rationalRow r)
  refine ⟨G,κ,?_,?_,?_⟩
  · intro n
    refine ⟨hnon n,?_⟩
    intro r hr
    refine ⟨wordFiberCard_pos (w n) (rationalRow r),?_,?_⟩
    · intro b hb
      dsimp only [κ,wordFiberCard]
      convert (hrows n r hr).2 b hb using 1 <;> congr 1 <;> ext v <;>
        simp only [Finset.mem_filter]
    · rw [hcard n,(hrows n r hr).1]
      exact wordOrbit_card_fiber_product (n+1) (w n) (rationalRow r)
  · exact hj.congr' (Eventually.of_forall (fun n => by dsimp only; rw [hcard n]))
  · intro r hr
    have ht := hproj ℚ (rationalRow r)
    refine ⟨ht.congr' (Eventually.of_forall (fun n => by dsimp only; rw [(hrows n r hr).1])),?_⟩
    exact (hj.sub ht).congr' (Eventually.of_forall (fun n => by
      dsimp only [κ]
      rw [wordFiberCard_log,sub_div]))


theorem rationalRow_snd (z : ℤ × ℤ) : rationalRow (0,1) z = (z.2 : ℚ) := by
  simp [rationalRow]

theorem rationalRow_snd_fun : rationalRow (0,1) = (fun z : ℤ × ℤ => (z.2 : ℚ)) := by
  funext z
  exact rationalRow_snd z

theorem rationalRow_slope_fun (r : ℚ) :
    rationalRow (1,r) = (fun z : ℤ × ℤ => (z.1 : ℚ)+r*(z.2 : ℚ)) := by
  funext z
  simp [rationalRow]

theorem rationalRow_snd_image_card (G : Finset (ℤ × ℤ)) :
    (G.image (rationalRow (0,1))).card = (G.image Prod.snd).card := by
  have he : G.image (rationalRow (0,1)) =
      (G.image Prod.snd).image (fun y : ℤ => (y : ℚ)) := by
    rw [Finset.image_image]
    congr 1
    funext z
    exact rationalRow_snd z
  rw [he]
  exact Finset.card_image_of_injOn Int.cast_injective.injOn

theorem rationalRow_snd_filter (G : Finset (ℤ × ℤ)) (y : ℤ) :
    G.filter (fun z => rationalRow (0,1) z = (y : ℚ)) = G.filter (fun z => z.2 = y) := by
  ext z
  simp only [Finset.mem_filter,rationalRow_snd,Int.cast_inj]

/-- Pohoata–Zakharov's finite-set approximation stage, in natural-log rate
form. The law has arbitrary real probabilities on finite rational support.
Joint, every prescribed slope, vertical and conditional entropy rates refer
to the same sequence of integer-pair sets with exactly uniform fibers. -/
theorem rationalSets_entropy_sequence (p : FiniteLaw (ℚ × ℚ)) (R : Finset ℚ) :
    ∃ (G : ℕ → Finset (ℤ × ℤ)) (κ : ℕ → ℕ),
      (∀ n, (G n).Nonempty ∧ 0 < κ n ∧
        (∀ y ∈ (G n).image Prod.snd, ((G n).filter (fun z => z.2 = y)).card = κ n) ∧
        (G n).card = ((G n).image Prod.snd).card * κ n) ∧
      Tendsto (fun n => Real.log ((G n).card : ℝ)/((n : ℝ)+1)) atTop (𝓝 (entropy p)) ∧
      Tendsto (fun n => Real.log (((G n).image Prod.snd).card : ℝ)/((n : ℝ)+1))
        atTop (𝓝 (entropy (FiniteLaw.snd p))) ∧
      Tendsto (fun n => Real.log (κ n : ℝ)/((n : ℝ)+1)) atTop (𝓝 (condEntropy p)) ∧
      ∀ r ∈ R,
        Tendsto (fun n => Real.log (((G n).image
          (fun z : ℤ × ℤ => (z.1 : ℚ)+r*(z.2 : ℚ))).card : ℝ)/((n : ℝ)+1))
          atTop (𝓝 (projEntropy p r)) := by
  obtain ⟨D,q,hD,he,hjoint,hprojection⟩ := integer_denominator_clearing p
  let Rrows : Finset (ℚ × ℚ) := R.image (fun r => (1,r))
  obtain ⟨G,κ,hsets,hj,hrows⟩ := finiteIntegerSets_entropy_sequence q Rrows
  have hyrow : (0,1) ∈ encodingRows Rrows := by simp [encodingRows]
  have hY : entropy (FiniteLaw.map (rationalRow (0,1)) q) = entropy (FiniteLaw.snd p) := by
    rw [rationalRow_snd_fun]
    change entropy (FiniteLaw.map (fun z : ℤ × ℤ => projection ⊤ ((z.1 : ℚ),(z.2 : ℚ))) q) =
      projEntropy p ⊤
    exact hprojection ⊤
  have hκ := (hrows (0,1) hyrow).2
  rw [hjoint,hY,chain_rule,add_sub_cancel_left] at hκ
  refine ⟨G,fun n => κ n (0,1),?_,?_,?_,hκ,?_⟩
  · intro n
    refine ⟨(hsets n).1,((hsets n).2 (0,1) hyrow).1,?_,?_⟩
    · intro y hy
      have hmem : (y : ℚ) ∈ (G n).image (rationalRow (0,1)) := by
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_image.mpr ⟨z,hz,rationalRow_snd z⟩
      have hc := ((hsets n).2 (0,1) hyrow).2.1 (y : ℚ) hmem
      rw [rationalRow_snd_filter] at hc
      exact hc
    · have hc := ((hsets n).2 (0,1) hyrow).2.2
      rw [rationalRow_snd_image_card] at hc
      exact hc
  · simpa only [hjoint] using hj
  · have ht := (hrows (0,1) hyrow).1
    simpa only [rationalRow_snd_image_card,hY] using ht
  · intro r hr
    have hrrow : (1,r) ∈ encodingRows Rrows :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r,hr,rfl⟩)
    have ht := (hrows (1,r) hrrow).1
    have heq : entropy (FiniteLaw.map (rationalRow (1,r)) q) = projEntropy p r := by
      rw [rationalRow_slope_fun]
      exact hprojection (r : Slope)
    rw [heq,rationalRow_slope_fun] at ht
    exact ht


/-- A rate limit supplies simultaneous additive entropy approximations;
no positivity of any target entropy is required. -/
theorem rationalSets_entropy_approximation (p : FiniteLaw (ℚ × ℚ)) (R : Finset ℚ)
    (ε : ℝ) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ (N : ℕ) (G : Finset (ℤ × ℤ)) (κ : ℕ), N₀ ≤ N ∧ 0 < N ∧
      G.Nonempty ∧ 0 < κ ∧
      (∀ y ∈ G.image Prod.snd, (G.filter (fun z => z.2 = y)).card = κ) ∧
      G.card = (G.image Prod.snd).card * κ ∧
      |Real.log (G.card : ℝ)/(N : ℝ)-entropy p| < ε ∧
      |Real.log ((G.image Prod.snd).card : ℝ)/(N : ℝ)-entropy (FiniteLaw.snd p)| < ε ∧
      |Real.log (κ : ℝ)/(N : ℝ)-condEntropy p| < ε ∧
      ∀ r ∈ R, |Real.log ((G.image
        (fun z : ℤ × ℤ => (z.1 : ℚ)+r*(z.2 : ℚ))).card : ℝ)/(N : ℝ)-projEntropy p r| < ε := by
  obtain ⟨G,κ,hsets,hjoint,hY,hκ,hrows⟩ := rationalSets_entropy_sequence p R
  have hevent {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) :
      ∀ᶠ n in atTop, |f n-a| < ε := by
    simpa only [Metric.mem_ball,Real.dist_eq] using hf.eventually (Metric.ball_mem_nhds a hε)
  have hj' := hevent hjoint
  have hy' := hevent hY
  have hk' := hevent hκ
  have hr' : ∀ᶠ n in atTop, ∀ r ∈ R,
      |Real.log (((G n).image
        (fun z : ℤ × ℤ => (z.1 : ℚ)+r*(z.2 : ℚ))).card : ℝ)/((n : ℝ)+1)-projEntropy p r| < ε :=
    (eventually_all_finset R).mpr (fun r hr => hevent (hrows r hr))
  have he := hj'.and (hy'.and (hk'.and hr'))
  obtain ⟨n,hn,hgood⟩ := (he.and (eventually_ge_atTop N₀)).exists
  refine ⟨n+1,G n,κ n,by omega,by omega,(hsets n).1,(hsets n).2.1,
    (hsets n).2.2.1,(hsets n).2.2.2,?_,?_,?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one] using hn.1
  · simpa only [Nat.cast_add,Nat.cast_one] using hn.2.1
  · simpa only [Nat.cast_add,Nat.cast_one] using hn.2.2.1
  · simpa only [Nat.cast_add,Nat.cast_one] using hn.2.2.2


/-- Reindex a rate normalized by n + 1 to one normalized by N. -/
theorem tendsto_rate_nat_scale {f : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto (fun n => f n/((n : ℝ)+1)) atTop (𝓝 a)) :
    Tendsto (fun N => f (N-1)/(N : ℝ)) atTop (𝓝 a) := by
  have ht := hf.comp (tendsto_sub_atTop_nat 1)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hc : ((N-1 : ℕ) : ℝ)+1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
  dsimp only [Function.comp_def]
  rw [hc]

/-- The finite-set sequence, with rates normalized by the length N. -/
theorem rationalSets_entropy_sequence_nat_scale (p : FiniteLaw (ℚ × ℚ)) (R : Finset ℚ) :
    ∃ (G : ℕ → Finset (ℤ × ℤ)) (κ : ℕ → ℕ),
      (∀ n, (G n).Nonempty ∧ 0 < κ n ∧
        (∀ y ∈ (G n).image Prod.snd, ((G n).filter (fun z => z.2 = y)).card = κ n) ∧
        (G n).card = ((G n).image Prod.snd).card * κ n) ∧
      Tendsto (fun n => Real.log ((G n).card : ℝ)/(n : ℝ)) atTop (𝓝 (entropy p)) ∧
      Tendsto (fun n => Real.log (((G n).image Prod.snd).card : ℝ)/(n : ℝ))
        atTop (𝓝 (entropy (FiniteLaw.snd p))) ∧
      Tendsto (fun n => Real.log (κ n : ℝ)/(n : ℝ)) atTop (𝓝 (condEntropy p)) ∧
      ∀ r ∈ R,
        Tendsto (fun n => Real.log (((G n).image
          (fun z : ℤ × ℤ => (z.1 : ℚ)+r*(z.2 : ℚ))).card : ℝ)/(n : ℝ))
          atTop (𝓝 (projEntropy p r)) := by
  obtain ⟨G,κ,hsets,hjoint,hY,hκ,hrows⟩ := rationalSets_entropy_sequence p R
  refine ⟨fun N => G (N-1),fun N => κ (N-1),fun N => hsets (N-1),
    tendsto_rate_nat_scale hjoint,tendsto_rate_nat_scale hY,tendsto_rate_nat_scale hκ,?_⟩
  intro r hr
  exact tendsto_rate_nat_scale (hrows r hr)

end SumDifference.Homogenization
