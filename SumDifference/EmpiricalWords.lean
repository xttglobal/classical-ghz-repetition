/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Entropy.FiniteEntropy
import SumDifference.LatticeMesh
import SumDifference.TypeClassEntropy

/-! Constructed empirical words for arbitrary real-weight finite laws.
Floor counts with one remainder atom have exact length and converge to the
real masses; finite word orbits recover joint and every projected entropy,
with one sequence chosen before all projections. -/

noncomputable section
open Filter
open scoped BigOperators Topology Classical
namespace SumDifference.Homogenization
open Foundations.Entropy

def rawCounts {α : Type*} (w : α → ℝ) (n : ℕ) (a : α) : ℕ :=
  Nat.floor (((n : ℝ)+1)*w a)

def roundedCounts {α : Type*} [Fintype α] (w : α → ℝ) (a₀ : α) (n : ℕ) (a : α) : ℕ :=
  if a = a₀ then n+1-∑ b ∈ Finset.univ.erase a₀, rawCounts w n b else rawCounts w n a

/-- Floor counts never use more than the full word length. -/
theorem rawCounts_sum_le {α : Type*} [Fintype α] (w : α → ℝ)
    (hp : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1) (n : ℕ) :
    ∑ a, rawCounts w n a ≤ n+1 := by
  have hh : (∑ a, rawCounts w n a : ℕ) ≤ n+1 := by
    have hc : (∑ a, (rawCounts w n a : ℝ)) ≤ (n : ℝ)+1 := by
      calc
        _ ≤ ∑ a, ((n : ℝ)+1)*w a := Finset.sum_le_sum (fun a _ =>
          Nat.floor_le (mul_nonneg (by positivity) (hp a)))
        _ = (n : ℝ)+1 := by rw [← Finset.mul_sum,hm,mul_one]
    exact_mod_cast hc
  exact hh

theorem rawCounts_other_sum_le {α : Type*} [Fintype α] (w : α → ℝ)
    (hp : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1) (a₀ : α) (n : ℕ) :
    ∑ a ∈ Finset.univ.erase a₀, rawCounts w n a ≤ n+1 := by
  have hh := rawCounts_sum_le w hp hm n
  have he := Finset.sum_erase_add Finset.univ (rawCounts w n) (Finset.mem_univ a₀)
  omega

/-- The unused floor count is assigned to a selected atom, giving exact length. -/
theorem roundedCounts_sum {α : Type*} [Fintype α] (w : α → ℝ)
    (hp : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1) (a₀ : α) (n : ℕ) :
    ∑ a, roundedCounts w a₀ n a = n+1 := by
  rw [← Finset.sum_erase_add Finset.univ (roundedCounts w a₀ n) (Finset.mem_univ a₀)]
  have he : ∑ a ∈ Finset.univ.erase a₀, roundedCounts w a₀ n a =
      ∑ a ∈ Finset.univ.erase a₀, rawCounts w n a := by
    apply Finset.sum_congr rfl
    intro a ha
    simp only [roundedCounts,if_neg (Finset.ne_of_mem_erase ha)]
  rw [he]
  simp only [roundedCounts,if_pos rfl]
  exact Nat.add_sub_of_le (rawCounts_other_sum_le w hp hm a₀ n)

/-- Raw floor fractions converge to their real weights. -/
theorem rawCounts_tendsto {α : Type*} (w : α → ℝ) (hp : ∀ a, 0 ≤ w a) (a : α) :
    Tendsto (fun n => (rawCounts w n a : ℝ)/((n : ℝ)+1)) atTop (𝓝 (w a)) := by
  have he (n : ℕ) : (rawCounts w n a : ℝ)/((n : ℝ)+1) =
      SumDifference.LatticeMesh.meshScalar n (w a) := by
    unfold rawCounts SumDifference.LatticeMesh.meshScalar
    rw [natCast_floor_eq_intCast_floor (mul_nonneg (by positivity) (hp a))]
  simpa only [he] using SumDifference.LatticeMesh.meshScalar_tendsto (w a)

/-- Rounding preserves the limit for every atom, including the remainder atom. -/
theorem roundedCounts_tendsto {α : Type*} [Fintype α] (w : α → ℝ)
    (hp : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1) (a₀ a : α) :
    Tendsto (fun n => (roundedCounts w a₀ n a : ℝ)/((n : ℝ)+1)) atTop (𝓝 (w a)) := by
  by_cases ha : a = a₀
  · subst a
    have hother := tendsto_finsetSum (Finset.univ.erase a₀) (fun b _ => rawCounts_tendsto w hp b)
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hother
    have htarget : 1-∑ b ∈ Finset.univ.erase a₀, w b = w a₀ := by
      have hh := Finset.sum_erase_add Finset.univ w (Finset.mem_univ a₀)
      rw [hm] at hh
      linarith
    rw [htarget] at hlim
    apply hlim.congr'
    exact Eventually.of_forall (fun n => by
      change 1-(∑ b ∈ Finset.univ.erase a₀, (rawCounts w n b : ℝ)/((n : ℝ)+1)) =
        (roundedCounts w a₀ n a₀ : ℝ)/((n : ℝ)+1)
      rw [roundedCounts,if_pos rfl,Nat.cast_sub (rawCounts_other_sum_le w hp hm a₀ n)]
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sum]
      rw [← Finset.sum_div]
      field_simp)
  · simpa only [roundedCounts,if_neg ha] using rawCounts_tendsto w hp a

/-- Every finite law's real masses sum to one on its entire finite alphabet. -/
theorem finiteLaw_sum_mass_univ {α : Type*} [Fintype α] (p : FiniteLaw α) :
    ∑ a, p.mass a = 1 := by
  calc
    _ = ∑ a ∈ p.support, p.mass a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      exact (p.mass_eq_zero a).mpr ha
    _ = 1 := p.sum_mass

/-- A word index is a symbol together with one of its count indices. -/
def countIndexEquiv {α : Type*} [Fintype α] (N : ℕ) (k : α → ℕ) (hsum : ∑ a, k a = N) :
    Fin N ≃ (Σ a, Fin (k a)) :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_sigma,hsum])

def wordOfCounts {α : Type*} [Fintype α] (N : ℕ) (k : α → ℕ) (hsum : ∑ a, k a = N) :
    Fin N → α := fun i => (countIndexEquiv N k hsum i).1

def sigmaFirstFiberEquiv {α : Type*} (k : α → ℕ) (a : α) :
    {v : (Σ b, Fin (k b)) // v.1 = a} ≃ Fin (k a) where
  toFun v := v.property ▸ v.val.2
  invFun i := ⟨⟨a,i⟩,rfl⟩
  left_inv v := by rcases v with ⟨⟨b,i⟩,h⟩; cases h; rfl
  right_inv _ := rfl

/-- The constructed word has exactly the requested number of each symbol. -/
theorem wordOfCounts_count {α : Type*} [Fintype α] (N : ℕ) (k : α → ℕ)
    (hsum : ∑ a, k a = N) (a : α) :
    Fintype.card {i : Fin N // wordOfCounts N k hsum i = a} = k a := by
  let e := (Equiv.subtypeEquiv (countIndexEquiv N k hsum)
    (show ∀ i : Fin N, wordOfCounts N k hsum i = a ↔ (countIndexEquiv N k hsum i).1 = a from
      fun _ => Iff.rfl)).trans (sigmaFirstFiberEquiv k a)
  rw [Fintype.card_congr e,Fintype.card_fin]

/-- Sampling a uniformly chosen coordinate gives a finite law. -/
def wordLaw {α : Type*} (n : ℕ) (w : Fin (n+1) → α) : FiniteLaw α :=
  FiniteLaw.map w (FiniteLaw.uniform Finset.univ Finset.univ_nonempty)

theorem wordLaw_mass {α : Type*} (n : ℕ) (w : Fin (n+1) → α) (a : α) :
    (wordLaw n w).mass a = (Fintype.card {i : Fin (n+1) // w i = a} : ℝ)/((n : ℝ)+1) := by
  rw [wordLaw,FiniteLaw.mass_map,FiniteLaw.support_uniform]
  simp only [FiniteLaw.mass_uniform,Finset.mem_univ,if_true,Finset.card_univ,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,← Fintype.card_subtype,div_eq_mul_inv]

/-- The same masses, summed on the whole finite source alphabet. -/
theorem finiteLaw_mass_map_univ {α β : Type*} [Fintype α] (p : FiniteLaw α) (h : α → β) (b : β) :
    (FiniteLaw.map h p).mass b = ∑ a, if h a = b then p.mass a else 0 := by
  rw [FiniteLaw.mass_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  simp only [(p.mass_eq_zero a).mpr ha,ite_self]

/-- Finite pushforward masses preserve pointwise mass convergence. -/
theorem finiteLaw_map_mass_tendsto {α β : Type*} [Fintype α]
    (p : FiniteLaw α) (q : ℕ → FiniteLaw α)
    (hm : ∀ a, Tendsto (fun n => (q n).mass a) atTop (𝓝 (p.mass a))) (h : α → β) (b : β) :
    Tendsto (fun n => (FiniteLaw.map h (q n)).mass b) atTop (𝓝 ((FiniteLaw.map h p).mass b)) := by
  simp only [finiteLaw_mass_map_univ]
  apply tendsto_finsetSum
  intro a _
  by_cases ha : h a = b
  · simpa only [if_pos ha] using hm a
  · simp only [if_neg ha]
    exact tendsto_const_nhds

/-- The rounded word of an arbitrary real-weight finite law. -/
def empiricalWord {α : Type*} [Fintype α] (p : FiniteLaw α) (a₀ : α) (n : ℕ) : Fin (n+1) → α :=
  wordOfCounts (n+1) (roundedCounts p.mass a₀ n)
    (roundedCounts_sum p.mass p.mass_nonneg (finiteLaw_sum_mass_univ p) a₀ n)

theorem empiricalWord_count {α : Type*} [Fintype α] (p : FiniteLaw α) (a₀ a : α) (n : ℕ) :
    Fintype.card {i : Fin (n+1) // empiricalWord p a₀ n i = a} = roundedCounts p.mass a₀ n a :=
  wordOfCounts_count _ _ _ _

/-- Coordinate-sampling laws of the explicit empirical words converge atomwise. -/
theorem empiricalWord_mass_tendsto {α : Type*} [Fintype α] (p : FiniteLaw α) (a₀ a : α) :
    Tendsto (fun n => (wordLaw n (empiricalWord p a₀ n)).mass a) atTop (𝓝 (p.mass a)) := by
  simp only [wordLaw_mass,empiricalWord_count]
  exact roundedCounts_tendsto p.mass p.mass_nonneg (finiteLaw_sum_mass_univ p) a₀ a

/-- The same empirical word sequence approximates every symbol projection. -/
theorem empiricalWord_projection_count_tendsto {α β : Type*} [Fintype α]
    (p : FiniteLaw α) (a₀ : α) (h : α → β) (b : β) :
    Tendsto (fun n => (Fintype.card {i : Fin (n+1) // h (empiricalWord p a₀ n i) = b} : ℝ)/
      ((n : ℝ)+1)) atTop (𝓝 ((FiniteLaw.map h p).mass b)) := by
  have ht := finiteLaw_map_mass_tendsto p (fun n => wordLaw n (empiricalWord p a₀ n))
    (empiricalWord_mass_tendsto p a₀) h b
  have he (n : ℕ) : FiniteLaw.map h (wordLaw n (empiricalWord p a₀ n)) =
      wordLaw n (h ∘ empiricalWord p a₀ n) := FiniteLaw.map_comp h _ _
  apply ht.congr'
  exact Eventually.of_forall (fun n => by
    dsimp only
    rw [he n,wordLaw_mass]
    exact congrArg (fun m : ℕ => (m : ℝ)/((n : ℝ)+1)) (Fintype.card_congr (Equiv.refl _)))

/-- Entropy rate of word orbits from their atom-count limits. -/
theorem wordOrbit_entropy_of_counts_tendsto {α : Type*} [Fintype α]
    (w : ∀ n, Fin (n+1) → α) (p : FiniteLaw α)
    (hc : ∀ a, Tendsto (fun n => (Fintype.card {i : Fin (n+1) // w n i = a} : ℝ)/
      ((n : ℝ)+1)) atTop (𝓝 (p.mass a))) :
    Tendsto (fun n => Real.log ((wordOrbit (n+1) (w n)).card : ℝ)/((n : ℝ)+1))
      atTop (𝓝 (entropy p)) := by
  have hs (n : ℕ) : ∑ a, Fintype.card {i : Fin (n+1) // w n i = a} = n+1 := by
    calc
      _ = Fintype.card (Σ a, {i : Fin (n+1) // w n i = a}) := Fintype.card_sigma.symm
      _ = Fintype.card (Fin (n+1)) := Fintype.card_congr (Equiv.sigmaFiberEquiv (w n))
      _ = n+1 := Fintype.card_fin _
  rw [entropy_eq_sum_of_support_subset p Finset.univ (Finset.subset_univ _)]
  have ht := multinomial_entropy_tendsto
    (fun n a => Fintype.card {i : Fin (n+1) // w n i = a}) p.mass hs hc
  apply ht.congr'
  exact Eventually.of_forall (fun n => by
    dsimp only
    rw [wordOrbit_card_multinomial])

/-- Restrict a symbol map to its finite image. -/
def symbolImage {α β : Type*} [Fintype α] (h : α → β) : Finset β := Finset.univ.image h

def finiteSymbolMap {α β : Type*} [Fintype α] (h : α → β) (a : α) : symbolImage h :=
  ⟨h a,Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩⟩

theorem wordOrbit_finiteSymbol_card {α β : Type*} [Fintype α]
    (N : ℕ) (w : Fin N → α) (h : α → β) :
    (wordOrbit N (finiteSymbolMap h ∘ w)).card = (wordOrbit N (h ∘ w)).card := by
  have hi : Function.Injective (fun v : Fin N → symbolImage h => Subtype.val ∘ v) := by
    intro x y hxy
    funext i
    exact Subtype.ext (congrFun hxy i)
  have hh := congrArg Finset.card (wordOrbit_image N (finiteSymbolMap h ∘ w) (fun b : symbolImage h => (b : β)))
  rw [Finset.card_image_of_injOn hi.injOn] at hh
  exact hh

/-- The finite-image law has exactly the projection entropy. -/
theorem finiteSymbol_entropy {α β : Type*} [Fintype α] (p : FiniteLaw α) (h : α → β) :
    entropy (FiniteLaw.map (finiteSymbolMap h) p) = entropy (FiniteLaw.map h p) := by
  have hh := entropy_map_of_injective (fun b : symbolImage h => (b : β))
    (FiniteLaw.map (finiteSymbolMap h) p) Subtype.val_injective
  rw [FiniteLaw.map_comp] at hh
  exact hh.symm

/-- One explicit real-probability empirical word sequence has the entropy
rate of every projection, with no finite target alphabet restriction. -/
theorem empiricalWord_projection_entropy_rate {α β : Type*} [Fintype α]
    (p : FiniteLaw α) (a₀ : α) (h : α → β) :
    Tendsto (fun n => Real.log ((wordOrbit (n+1) (h ∘ empiricalWord p a₀ n)).card : ℝ)/
      ((n : ℝ)+1)) atTop (𝓝 (entropy (FiniteLaw.map h p))) := by
  have ht := wordOrbit_entropy_of_counts_tendsto
    (fun n => finiteSymbolMap h ∘ empiricalWord p a₀ n) (FiniteLaw.map (finiteSymbolMap h) p)
    (empiricalWord_projection_count_tendsto p a₀ (finiteSymbolMap h))
  simpa only [wordOrbit_finiteSymbol_card,finiteSymbol_entropy] using ht

/-- The joint entropy rate, using the identical word sequence. -/
theorem empiricalWord_joint_entropy_rate {α : Type*} [Fintype α]
    (p : FiniteLaw α) (a₀ : α) :
    Tendsto (fun n => Real.log ((wordOrbit (n+1) (empiricalWord p a₀ n)).card : ℝ)/
      ((n : ℝ)+1)) atTop (𝓝 (entropy p)) := by
  simpa only [Function.id_comp,FiniteLaw.map_id] using empiricalWord_projection_entropy_rate p a₀ id

/-- The empirical sequence is constructed before all symbol projections. -/
theorem empiricalWords_entropy_sequence {α : Type*} [Fintype α] (p : FiniteLaw α) :
    ∃ w : ∀ n, Fin (n+1) → α,
      Tendsto (fun n => Real.log ((wordOrbit (n+1) (w n)).card : ℝ)/((n : ℝ)+1))
        atTop (𝓝 (entropy p)) ∧
      ∀ (β : Type*) (h : α → β),
        Tendsto (fun n => Real.log ((wordOrbit (n+1) (h ∘ w n)).card : ℝ)/((n : ℝ)+1))
          atTop (𝓝 (entropy (FiniteLaw.map h p))) := by
  let a₀ := p.support_nonempty.choose
  exact ⟨empiricalWord p a₀,empiricalWord_joint_entropy_rate p a₀,
    fun β h => empiricalWord_projection_entropy_rate p a₀ h⟩

/-- An arbitrary finite law represented on its finite support alphabet. -/
def supportLaw {α : Type*} (p : FiniteLaw α) : FiniteLaw p.support :=
  FiniteLaw.ofWeights Finset.univ (fun a => p.mass a.val) (fun a => p.mass_nonneg a.val)
    (by simpa only [Finset.sum_coe_sort] using p.sum_mass)
    (fun a ha => False.elim (ha (Finset.mem_univ a)))

@[simp] theorem supportLaw_mass {α : Type*} (p : FiniteLaw α) (a : p.support) :
    (supportLaw p).mass a = p.mass a.val := by simp only [supportLaw,FiniteLaw.mass_ofWeights]

theorem supportLaw_atom_mem {α : Type*} (p : FiniteLaw α) (a : p.support) :
    a ∈ (supportLaw p).support := by
  by_contra ha
  have hz := ((supportLaw p).mass_eq_zero a).mpr ha
  rw [supportLaw_mass] at hz
  exact (p.mass_pos a.property).ne' hz

/-- This support representation pushes forward to the original law. -/
theorem supportLaw_map_val {α : Type*} (p : FiniteLaw α) :
    FiniteLaw.map (fun a : p.support => (a : α)) (supportLaw p) = p := by
  apply FiniteLaw.ext_mass
  intro a
  by_cases ha : a ∈ p.support
  · have hh := FiniteLaw.mass_map_of_injOn (fun b : p.support => (b : α))
      (supportLaw p) Subtype.val_injective.injOn (supportLaw_atom_mem p ⟨a,ha⟩)
    simpa only [supportLaw_mass] using hh
  · have hnot : ∀ b : p.support, (b : α) ≠ a := by
      intro b he
      exact ha (he ▸ b.property)
    rw [finiteLaw_mass_map_univ]
    simp only [hnot,if_false,Finset.sum_const_zero]
    exact ((p.mass_eq_zero a).mpr ha).symm

/-- Finite word sets approximate every finite law on any ambient type.
One sequence is constructed before quantification over all symbol projections;
all entropy rates concern the original law, with arbitrary real masses. -/
theorem finiteWords_entropy_sequence {α : Type*} (p : FiniteLaw α) :
    ∃ w : ∀ n, Fin (n+1) → α,
      Tendsto (fun n => Real.log ((wordOrbit (n+1) (w n)).card : ℝ)/((n : ℝ)+1))
        atTop (𝓝 (entropy p)) ∧
      ∀ (β : Type*) (h : α → β),
        Tendsto (fun n => Real.log ((wordOrbit (n+1) (h ∘ w n)).card : ℝ)/((n : ℝ)+1))
          atTop (𝓝 (entropy (FiniteLaw.map h p))) := by
  let a₀ : p.support := ⟨p.support_nonempty.choose,p.support_nonempty.choose_spec⟩
  let w := empiricalWord (supportLaw p) a₀
  have hj := empiricalWord_projection_entropy_rate (supportLaw p) a₀ (fun a : p.support => (a : α))
  rw [supportLaw_map_val] at hj
  refine ⟨fun n => (fun a : p.support => (a : α)) ∘ w n,hj,?_⟩
  intro β h
  have ht := empiricalWord_projection_entropy_rate (supportLaw p) a₀ (h ∘ fun a : p.support => (a : α))
  rw [← FiniteLaw.map_comp,supportLaw_map_val] at ht
  exact ht

end SumDifference.Homogenization
