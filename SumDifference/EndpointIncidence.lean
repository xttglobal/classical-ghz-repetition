/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference.WeightedEndpoint
import SumDifference.FiniteSetApproximation

/-! An epsilon-removable incidence test on simultaneously regular integer
projection fibres.  The loss is measured in cardinality, independent of the
ambient diameter and the radix used to encode the type class. -/

noncomputable section
open scoped Classical Topology BigOperators
open Filter Foundations.Entropy Foundations.Entropy.FiniteLaw
open SumDifference.Homogenization
namespace SumDifference.Endpoint

abbrev Row := ℚ × ℚ
abbrev Grid := Finset (ℤ × ℤ)

def rows : Finset Row := {(1,-1),(1,1),(1,0),(0,1)}

def logSize (G : Grid) (r : Row) := Real.log (((G.image (rationalRow r)).card):ℝ)
def rowH (p : FiniteLaw (ℤ × ℤ)) (r : Row) := entropy (map (rationalRow r) p)

def setScore (G : Grid) := score beta (logSize G (1,-1)) (Real.log (G.card:ℝ))
  (logSize G (1,1)) (logSize G (1,0)) (logSize G (0,1))
def lawScore (p : FiniteLaw (ℤ × ℤ)) := score beta (rowH p (1,-1)) (entropy p)
  (rowH p (1,1)) (rowH p (1,0)) (rowH p (0,1))

def Regular (G : Grid) : Prop := ∀ r ∈ rows, ∃ k : ℕ, 0 < k ∧
  (∀ y ∈ G.image (rationalRow r), (G.filter (fun z => rationalRow r z = y)).card = k) ∧
  G.card = (G.image (rationalRow r)).card * k

theorem regular_row_entropy {G : Grid} (hn : G.Nonempty) (hr : Regular G)
    (r : Row) (hm : r ∈ rows) : rowH (uniform G hn) r = logSize G r := by
  let f := rationalRow r
  obtain ⟨k,hk,hfiber,hcard⟩ := hr r hm
  have him : (G.image f).Nonempty := hn.image f
  have he : map f (uniform G hn) = uniform (G.image f) him := by
    apply ext_mass
    intro y
    by_cases hy : y ∈ G.image f
    · rw [mass_map,support_uniform,mass_uniform,if_pos hy]
      calc
        _ = ∑ z ∈ G, if f z = y then (G.card:ℝ)⁻¹ else 0 := by
          apply Finset.sum_congr rfl
          intro z hz
          rw [mass_uniform,if_pos hz]
          split_ifs <;> rfl
        _ = ((G.filter (fun z => f z = y)).card:ℝ)*(G.card:ℝ)⁻¹ := by
          rw [← Finset.sum_filter]
          simp
        _ = _ := by
          rw [hfiber y hy,hcard,Nat.cast_mul]
          have hkn : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
          have hin : ((G.image f).card:ℝ) ≠ 0 := by exact_mod_cast him.card_pos.ne'
          field_simp [hkn,hin]
          rfl
    · have hq : y ∉ (map f (uniform G hn)).support := by simpa using hy
      simp [mass_uniform,hy,(mass_eq_zero _ _).mpr hq]
  change entropy (map f (uniform G hn)) = _
  rw [he,entropy_uniform]
  rfl

theorem regular_score {G : Grid} (hn : G.Nonempty) (hr : Regular G) :
    lawScore (uniform G hn) = setScore G := by
  unfold lawScore setScore
  rw [entropy_uniform]
  simp only [regular_row_entropy hn hr _ (by norm_num [rows] : ((1,-1):Row) ∈ rows),
    regular_row_entropy hn hr _ (by norm_num [rows] : ((1,1):Row) ∈ rows),
    regular_row_entropy hn hr _ (by norm_num [rows] : ((1,0):Row) ∈ rows),
    regular_row_entropy hn hr _ (by norm_num [rows] : ((0,1):Row) ∈ rows)]

private theorem regular_projection_rates (p : FiniteLaw (ℤ × ℤ)) :
    ∃ G : ℕ → Grid, (∀ n, (G n).Nonempty ∧ Regular (G n)) ∧
      Tendsto (fun n => Real.log ((G n).card:ℝ)/((n:ℝ)+1)) atTop (𝓝 (entropy p)) ∧
      ∀ r ∈ rows, Tendsto (fun n => logSize (G n) r/((n:ℝ)+1)) atTop (𝓝 (rowH p r)) := by
  obtain ⟨G,k,hreg,hj,hrows⟩ := finiteIntegerSets_entropy_sequence p rows
  have enc (r : Row) (h : r ∈ rows) : r ∈ encodingRows rows := Finset.mem_union_left _ h
  exact ⟨G,fun n => ⟨(hreg n).1,fun r hr => ⟨k n r,(hreg n).2 r (enc r hr)⟩⟩,
    hj,fun r hr => (hrows r (enc r hr)).1⟩

/-- Every finite law, including arbitrary real atom masses, has its weighted
score and joint entropy as simultaneous rates on exactly regular sets. -/
theorem regular_score_rates (p : FiniteLaw (ℤ × ℤ)) :
    ∃ G : ℕ → Grid, (∀ n, (G n).Nonempty ∧ Regular (G n)) ∧
      Tendsto (fun n => setScore (G n)/((n:ℝ)+1)) atTop (𝓝 (lawScore p)) ∧
      Tendsto (fun n => Real.log ((G n).card:ℝ)/((n:ℝ)+1)) atTop (𝓝 (entropy p)) := by
  obtain ⟨G,hreg,hj,hrow⟩ := regular_projection_rates p
  refine ⟨G,hreg,?_,hj⟩
  have hd := hrow (1,-1) (by norm_num [rows])
  have hs := hrow (1,1) (by norm_num [rows])
  have hv := hrow (1,0) (by norm_num [rows])
  have hw := hrow (0,1) (by norm_num [rows])
  have h := ((((hd.const_mul (2-beta)).add (hj.const_mul (beta-1))).sub
    (hs.const_mul (beta-4/3))).sub ((hv.add hw).const_mul (2/3)))
  apply h.congr'
  filter_upwards [] with n
  unfold setScore score
  ring

private theorem rate_iff_subpower (f : Grid → ℝ) (L : FiniteLaw (ℤ × ℤ) → ℝ)
    (hu : ∀ {G : Grid} (hn : G.Nonempty), Regular G → L (uniform G hn) = f G)
    (hr : ∀ p, ∃ G : ℕ → Grid, (∀ n, (G n).Nonempty ∧ Regular (G n)) ∧
      Tendsto (fun n => f (G n)/((n:ℝ)+1)) atTop (𝓝 (L p)) ∧
      Tendsto (fun n => Real.log ((G n).card:ℝ)/((n:ℝ)+1)) atTop (𝓝 (entropy p))) :
    (∀ p, L p ≤ 0) ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ G : Grid, G.Nonempty → Regular G →
      f G ≤ C + ε*Real.log (G.card:ℝ) := by
  constructor
  · intro h ε hε
    refine ⟨0,fun G hn hreg => ?_⟩
    have h0 := h (uniform G hn)
    rw [hu hn hreg] at h0
    have hg : (1:ℝ) ≤ G.card := by exact_mod_cast hn.card_pos
    linarith [mul_nonneg hε.le (Real.log_nonneg hg)]
  · intro h p
    obtain ⟨G,hreg,hscore,hjoint⟩ := hr p
    have hε (ε : ℝ) (he : 0 < ε) : L p ≤ ε*entropy p := by
      obtain ⟨C,hC⟩ := h ε he
      have hconst : Tendsto (fun n : ℕ => C/((n:ℝ)+1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
      have hlim := hconst.add (hjoint.const_mul ε)
      rw [zero_add] at hlim
      apply le_of_tendsto_of_tendsto' hscore hlim
      intro n
      have hh := div_le_div_of_nonneg_right (hC (G n) (hreg n).1 (hreg n).2)
        (show 0 ≤ (n:ℝ)+1 by positivity)
      simpa only [add_div,mul_div_assoc] using hh
    by_contra! hpos
    let ε := L p/(2*(entropy p+1))
    have he : 0 < ε := div_pos hpos (by linarith [entropy_nonneg p])
    have hsmall := hε ε he
    have hid : ε*(2*(entropy p+1)) = L p := div_mul_cancel₀ _ (by linarith [entropy_nonneg p])
    nlinarith

/-- Arbitrary epsilon power loss on sets regular in all four rows implies
the lossless inequality for every law; the converse has constant one. -/
theorem weighted_iff_regular_subpower :
    (∀ p : FiniteLaw (ℤ × ℤ), lawScore p ≤ 0) ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ G : Grid, G.Nonempty → Regular G →
        setScore G ≤ C + ε*Real.log (G.card:ℝ) :=
  rate_iff_subpower setScore lawScore regular_score regular_score_rates

open Foundations.Entropy.RationalGL2 in
theorem classical_SD_of_regular_subpower
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ G : Grid, G.Nonempty → Regular G →
      setScore G ≤ C + ε*Real.log (G.card:ℝ))
    (valid : ValidSlopeSystem standardInputs ((-1:ℚ):Slope)) :
    SD standardInputs ((-1:ℚ):Slope) valid = beta := by
  apply le_antisymm _ (GaussianLower.classical_ordinary_SD_lower valid)
  apply (ordinaryAdmissible_iff_SD_le _ _ valid beta).1
  intro p
  obtain ⟨_,q,_,_,hj,hr⟩ := integer_denominator_clearing p
  have h₁ (r : ℚ) : rowH q (1,r) = projEntropy p (r:Slope) := by
    unfold rowH
    rw [rationalRow_slope_fun]
    exact hr (r:Slope)
  have h₂ : rowH q (0,1) = projEntropy p ⊤ := by
    unfold rowH
    rw [rationalRow_snd_fun]
    exact hr ⊤
  have hq := weighted_iff_regular_subpower.mpr h q
  unfold lawScore score at hq
  rw [h₁,h₁,h₁,h₂,hj] at hq
  let M := maxInputEntropy standardInputs p
  have hV : projEntropy p ((0:ℚ):Slope) ≤ M := projEntropy_le_max _ _ (by simp [standardInputs])
  have hW : projEntropy p ⊤ ≤ M := projEntropy_le_max _ _ (by simp [standardInputs])
  have hS : projEntropy p ((1:ℚ):Slope) ≤ M := projEntropy_le_max _ _ (by simp [standardInputs])
  have hD : projEntropy p ((-1:ℚ):Slope) ≤ entropy p := entropy_map_le _ _
  have hj' := mul_le_mul_of_nonneg_left hD (show 0 ≤ beta-1 by linarith [beta_bounds.1])
  have hs' := mul_le_mul_of_nonneg_left hS (show 0 ≤ beta-4/3 by linarith [beta_bounds.1])
  change projEntropy p ((-1:ℚ):Slope) ≤ beta*M
  linarith

/-- The balanced score with the original maximum over the three inputs. -/
def maxScore (t j : ℝ) (h : Row → ℝ) : ℝ :=
  (2-t)*h (1,-1)+(t-1)*j-t*max (h (1,0)) (max (h (0,1)) (h (1,1)))

def maxSetScore (t : ℝ) (G : Grid) := maxScore t (Real.log (G.card:ℝ)) (logSize G)
def maxLawScore (t : ℝ) (p : FiniteLaw (ℤ × ℤ)) := maxScore t (entropy p) (rowH p)

theorem max_iff_regular_subpower (t : ℝ) :
    (∀ p, maxLawScore t p ≤ 0) ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
    ∀ G : Grid, G.Nonempty → Regular G → maxSetScore t G ≤ C + ε*Real.log (G.card:ℝ) := by
  apply rate_iff_subpower
  · intro G hn hr
    unfold maxLawScore maxSetScore maxScore
    rw [entropy_uniform]
    simp only [regular_row_entropy hn hr _ (by norm_num [rows] : ((1,-1):Row) ∈ rows),
      regular_row_entropy hn hr _ (by norm_num [rows] : ((1,1):Row) ∈ rows),
      regular_row_entropy hn hr _ (by norm_num [rows] : ((1,0):Row) ∈ rows),
      regular_row_entropy hn hr _ (by norm_num [rows] : ((0,1):Row) ∈ rows)]
  · intro p
    obtain ⟨G,hreg,hj,hr⟩ := regular_projection_rates p
    refine ⟨G,hreg,?_,hj⟩
    have hd := hr (1,-1) (by norm_num [rows])
    have hv := hr (1,0) (by norm_num [rows])
    have hw := hr (0,1) (by norm_num [rows])
    have hs := hr (1,1) (by norm_num [rows])
    have h := ((hd.const_mul (2-t)).add (hj.const_mul (t-1))).sub
      ((hv.max (hw.max hs)).const_mul t)
    apply h.congr'
    filter_upwards [] with n
    unfold maxSetScore maxScore
    have hpos : 0 ≤ (n:ℝ)+1 := by positivity
    simp only [max_div_div_right hpos]
    ring

open Foundations.Entropy.RationalGL2

private theorem standard_max (p : FiniteLaw (ℚ × ℚ)) :
    maxInputEntropy standardInputs p =
      max (projEntropy p ((0:ℚ):Slope)) (max (projEntropy p ⊤) (projEntropy p ((1:ℚ):Slope))) := by
  apply le_antisymm
  · apply maxInputEntropy_le _ _ (by simp [standardInputs])
    intro r hr
    simp only [standardInputs,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact le_max_left _ _
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
  · simp only [max_le_iff]
    exact ⟨projEntropy_le_max _ _ (by simp [standardInputs]),
      projEntropy_le_max _ _ (by simp [standardInputs]),projEntropy_le_max _ _ (by simp [standardInputs])⟩

/-- The exact ordinary exponent is characterized by subpower loss on
simultaneously regular sets, with no weighted-separation hypothesis. -/
theorem SD_le_iff_regular_subpower (t : ℝ) (ht : 1 ≤ t)
    (valid : ValidSlopeSystem standardInputs ((-1:ℚ):Slope)) :
    SD standardInputs ((-1:ℚ):Slope) valid ≤ t ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ G : Grid, G.Nonempty → Regular G →
        maxSetScore t G ≤ C + ε*Real.log (G.card:ℝ) := by
  rw [← max_iff_regular_subpower,← ordinaryAdmissible_iff_SD_le]
  constructor
  · intro ho p
    let q := map integerToRational p
    have he : entropy q = entropy p := entropy_map_of_injective _ _ integerToRational_injective
    have h₁ (r : ℚ) : projEntropy q (r:Slope) = rowH p (1,r) := by
      unfold rowH
      rw [rationalRow_slope_fun]
      exact map_comp (projection (r:Slope)) integerToRational p ▸ rfl
    have h₂ : projEntropy q ⊤ = rowH p (0,1) := by
      unfold rowH
      rw [rationalRow_snd_fun]
      exact map_comp (projection ⊤) integerToRational p ▸ rfl
    have hq := ordinary_implies_balanced _ _ valid t ho q
    rw [standard_max,h₁,h₁,h₁,h₂,he] at hq
    unfold maxLawScore maxScore
    linarith
  · intro h p
    obtain ⟨_,q,_,_,he,hr⟩ := integer_denominator_clearing p
    have h₁ (r : ℚ) : rowH q (1,r) = projEntropy p (r:Slope) := by
      unfold rowH
      rw [rationalRow_slope_fun]
      exact hr (r:Slope)
    have h₂ : rowH q (0,1) = projEntropy p ⊤ := by
      unfold rowH
      rw [rationalRow_snd_fun]
      exact hr ⊤
    have hq := h q
    unfold maxLawScore maxScore at hq
    rw [h₁,h₁,h₁,h₂,he,← standard_max] at hq
    have hd : projEntropy p ((-1:ℚ):Slope) ≤ entropy p := entropy_map_le _ _
    linarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht)]

theorem classical_SD_eq_iff_regular_subpower
    (valid : ValidSlopeSystem standardInputs ((-1:ℚ):Slope)) :
    SD standardInputs ((-1:ℚ):Slope) valid = beta ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ G : Grid, G.Nonempty → Regular G →
        maxSetScore beta G ≤ C + ε*Real.log (G.card:ℝ) := by
  rw [← SD_le_iff_regular_subpower beta (by linarith [beta_bounds.1]) valid]
  exact ⟨Eq.le,fun h => le_antisymm h (GaussianLower.classical_ordinary_SD_lower valid)⟩

end SumDifference.Endpoint
