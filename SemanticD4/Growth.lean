module

public import SemanticD4.Typical

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

open scoped Classical
open Filter Topology Real
variable {α : ℝ} {n m ℓ j : ℕ}

variable {w : ℕ} {x b γ δ a t : ℝ}

def budgetB (ℓ w : ℕ) (x b : ℝ) (n : ℕ) :=
  3 * (⌊x*n⌋₊ + max ℓ (⌊b*n⌋₊*w))

/-- Both integer inequalities, including the spare degree before multilinearisation. -/
theorem eventual_budget (ℓ : ℕ) (hw : 1 ≤ w) (hx : 0 < x) (hb : 0 < b)
    (hg : 0 < γ) (hd : 0 < δ) (hxb : x ≤ b)
    (hb1 : b ≤ 1/(4*((w:ℝ)+1))) (hb2 : b ≤ δ*γ/(8*((w:ℝ)+1))) :
    ∀ᶠ n : ℕ in atTop, 2*w ≤ ⌊x*n⌋₊ ∧ budgetB ℓ w x b n ≤ n ∧
        budgetB ℓ w x b n + 1 ≤ D δ ⌊γ*n⌋₊ := by
  have ht := (linear_limit (show 0 < δ*γ/8 by positivity)).eventually
    (eventually_ge_atTop (δ/2+2))
  filter_upwards [(floor_limit hx).eventually (eventually_ge_atTop (2*w)),
    (floor_limit hb).eventually (eventually_ge_atTop ℓ),ht] with n hk hr hsl
  have hm : ℓ ≤ ⌊b*n⌋₊*w := hr.trans (Nat.le_mul_of_pos_right _ hw)
  have hB : (budgetB ℓ w x b n:ℝ) ≤ 3*(w+1:ℝ)*b*n := by
    unfold budgetB
    rw [max_eq_right hm]
    push_cast
    have hx' := (Nat.floor_le (by positivity : 0 ≤ x*n)).trans
      (mul_le_mul_of_nonneg_right hxb (Nat.cast_nonneg n))
    have hr' := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ b*n))
      (Nat.cast_nonneg (α:=ℝ) w)
    linarith
  rw [le_div_iff₀ (by positivity)] at hb1 hb2
  have h1 := mul_le_mul_of_nonneg_right hb1 (Nat.cast_nonneg (α:=ℝ) n)
  have h2 := mul_le_mul_of_nonneg_right hb2 (Nat.cast_nonneg (α:=ℝ) n)
  have h3 := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (γ*n)).le hd.le
  refine ⟨hk,?_,Nat.le_floor ?_⟩
  · have hle : (budgetB ℓ w x b n:ℝ) ≤ n := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact_mod_cast hle
  · push_cast
    linarith

def score (w ℓ : ℕ) (b x a : ℝ) (n : ℕ) :=
  (⌊b*n⌋₊:ℝ)/4 * ((⌊x*n⌋₊:ℝ)/(2*n))^w - a*x^ℓ*n

theorem typical_score (hl : 3 ≤ ℓ) (ha : threshold ℓ < α) (h : Tuning α ℓ t) :
    ∀ᶠ n : ℕ in atTop, ∀ z : Samples α ℓ n, CensusOK α (radius α ℓ n) z →
      ∀ proofSeq : Refutation n (ℓ-1) (axiomsOf (formula z)),
      exp (score (ℓ-1) ℓ (rateR α ℓ) (fractionX t) (loss α ℓ) n) / 4 ≤ topCount proofSeq := by
  have hp := (rate_negative hl ha).1
  have ht := h.pos
  have hg := (gamma_range α hl).1
  have hx : 0 < fractionX t := by unfold fractionX; positivity
  have hw : 1 ≤ ℓ-1 := by omega
  have hR : 0 < Rcount α ℓ := lt_of_lt_of_le zero_lt_one (R_ge hl ha)
  have hd := delta_pos hl
  have hB := eventual_budget ℓ hw hx (rate_pos hl α) hg hd h.frac
    (min_le_left _ _) (min_le_right _ _)
  have hL := small_log (show 0 < α/32 * (t^4)^ℓ by positivity)
  have hM := (linear_limit (markov_gap hl h)).eventually (eventually_ge_atTop 1)
  filter_upwards [hB,hL,hM,cutoff_eventually,(floor_limit hg).eventually
    (eventually_ge_atTop 5)] with n hb hlog hgap hcut hs
  intro z hz proofSeq
  have ht1 : t ≤ 1 := h.small
  have he := risk_bound hl (Nat.floor_le (by positivity : 0 ≤ α*n)) hs ht.le ht1 hR
    h.tail h.short (by linarith) hcut hz
  exact cnf_size_from_risk hz.1.2.2 (fun i => (uniform_width z i).le) hx.le h.half
    (loss α ℓ) he hgap proofSeq hw hb.1 ⌊rateR α ℓ*n⌋₊ hb.2.1 hb.2.2

lemma floor_ratio (hb : 0 < b) :
    Tendsto (fun n : ℕ => (⌊b*n⌋₊:ℝ)/n) atTop (𝓝 b) := by
  have ht := (tendsto_nat_floor_div_atTop.comp (linear_limit hb)).mul_const b
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  field_simp

lemma score_ratio (hb : 0 < b) (hx : 0 < x) (a : ℝ) (w ℓ : ℕ) :
    Tendsto (fun n : ℕ => (score w ℓ b x a n - log 4) / n) atTop
      (𝓝 (b/4*(x/2)^w - a*x^ℓ)) := by
  have t := (((floor_ratio hb).div_const 4).mul (((floor_ratio hx).div_const 2).pow w)).sub
    (tendsto_const_nhds (x := a*x^ℓ))
  have hlog : Tendsto (fun n : ℕ => log 4 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := t.sub hlog
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold score
  rw [show (⌊x*n⌋₊:ℝ)/(2*n) = (⌊x*n⌋₊:ℝ)/n/2 by field_simp]
  field_simp

def exponentC (w : ℕ) (b x : ℝ) := b*x^w/(2^(w+4)*log 2)

lemma exponent_pos (w : ℕ) (hb : 0 < b) (hx : 0 < x) : 0 < exponentC w b x := by
  have := log_pos (by norm_num : (1:ℝ) < 2)
  unfold exponentC
  positivity

lemma exponent_gap (hb : 0 < b) (hx : 0 < x)
    (ha : a*x ≤ b/2^(w+3)) :
    log 2 * exponentC w b x < b/4*(x/2)^w - a*x^(w+1) := by
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  have h1 := mul_le_mul_of_nonneg_right ha (pow_nonneg hx.le w)
  have he : log 2 * exponentC w b x = b*x^w/2^(w+4) := by
    unfold exponentC
    field_simp
  rw [he,div_pow,pow_succ x w,pow_add (2:ℝ) w 4]
  rw [pow_add (2:ℝ) w 3] at h1
  have h0 : 0 < b*x^w/2^w := by positivity
  field_simp at h1 ⊢
  nlinarith [show 0 < b*x^w by positivity]

theorem score_exponential (hb : 0 < b) (hx : 0 < x)
    (ha : a*x ≤ b/2^(w+3)) :
    ∀ᶠ n : ℕ in atTop,
      (2:ℝ)^(exponentC w b x * n) ≤ exp (score w (w+1) b x a n) / 4 := by
  have ht := (score_ratio hb hx a w (w+1)).eventually_const_lt (exponent_gap hb hx ha)
  filter_upwards [ht,eventually_gt_atTop 0] with n he hn
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have h0 := (lt_div_iff₀ (by positivity : (0:ℝ)<n)).mp he
  have h1 := (exp_lt_exp.mpr h0).le
  rw [exp_sub,exp_log (by norm_num : (0:ℝ)<4),mul_assoc] at h1
  exact h1

end SemanticD4Core.D4
end
end

