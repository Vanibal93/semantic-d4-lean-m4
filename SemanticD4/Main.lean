module

public import SemanticD4.Growth

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

open scoped Classical
open Filter Topology Real
variable {α : ℝ} {n m ℓ j : ℕ}

/-! The original clause indices are retained throughout. The circuit bound is
universal over all root enumerations and proved separately from the lower
bound on topCount, so even an empty type of enumerations could not make the
latter conclusion vacuous. -/

def Large (c : ℝ) (w : ℕ) (F : CNF n m) : Prop :=
  Unsat F ∧ ∀ proofSeq : Refutation n w (axiomsOf F),
    (2:ℝ)^(c*n) ≤ (topCount proofSeq:ℝ) ∧
    ∀ roots : RootAccounting proofSeq, topCount proofSeq ≤ roots.size

lemma typical_large (hl : 3 ≤ ℓ) (ha : threshold ℓ < α) {t : ℝ} (h : Tuning α ℓ t) :
    ∀ᶠ n : ℕ in atTop, ∀ z : Samples α ℓ n, CensusOK α (radius α ℓ n) z →
      Large (exponentC (ℓ-1) (rateR α ℓ) (fractionX t)) (ℓ-1) (formula z) := by
  have hp := h.pos
  have hx : 0 < fractionX t := by unfold fractionX; positivity
  have he := score_exponential (w := ℓ-1) (rate_pos hl α) hx h.gain
  rw [Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] at he
  filter_upwards [he,typical_score hl ha h] with n h1 h2
  intro z hz
  exact ⟨hz.1.1,fun proofSeq => ⟨h1.trans (h2 z hz proofSeq),top_le_size proofSeq⟩⟩

/-- Theorem 1. A positive constant fixed before sampling. The probability is
over every ordered tuple of floor(α n) draws, including repeated clauses. -/
theorem main_random_lcnf (hl : 3 ≤ ℓ) (ha : threshold ℓ < α) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => chance (fun z : Panel n ⌊α*n⌋₊ ℓ =>
        Large c (ℓ-1) (formula z))) atTop (𝓝 1) := by
  obtain ⟨t,h⟩ := choose_tuning hl ha
  have ht := h.pos
  have hx : 0 < fractionX t := by unfold fractionX; positivity
  refine ⟨_,exponent_pos (ℓ-1) (rate_pos hl α) hx,?_⟩
  apply ((census_whp hl ha).transfer (typical_large hl ha h)).to_one
  filter_upwards [eventually_ge_atTop ℓ] with n hn
  exact panel_pos _ hn

lemma threshold_three : threshold 3 = log 2 / log (8/7) := by
  rw [threshold,show satFactor 3 = ((8:ℝ)/7)⁻¹ by unfold satFactor; norm_num,log_inv,neg_neg]

/-- Corollary 1. Ordinary random 3-CNFs and bottom fan-in two. -/
theorem random_3cnf_w2 (ha : log 2 / log (8/7) < α) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => chance (fun z : Panel n ⌊α*n⌋₊ 3 =>
        Large c 2 (formula z))) atTop (𝓝 1) := by
  rw [← threshold_three] at ha
  exact main_random_lcnf (ℓ := 3) le_rfl ha

end SemanticD4Core.D4
end
end

