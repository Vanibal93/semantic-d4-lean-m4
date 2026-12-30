module

public import SemanticD4.Risk

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

open scoped Classical
open Filter Topology Real
variable {α : ℝ} {n m ℓ j : ℕ}

/-- Vanishing failure probabilities on a family of finite sample spaces. -/
def Likely {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] (E : (n : ℕ) → Ω n → Prop) :=
  Tendsto (fun n => chance (fun z => ¬E n z)) atTop (𝓝 0)

section
variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {E H : (n : ℕ) → Ω n → Prop}

theorem Likely.inter (he : Likely E) (hh : Likely H) :
    Likely (fun n z => E n z ∧ H n z) := by
  have ht := Tendsto.add he hh
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => chance_nn _) (Eventually.of_forall fun n => ?_)
  refine (chance_le ?_).trans (chance_or (fun z => ¬E n z) (fun z => ¬H n z))
  exact fun z h => or_iff_not_imp_left.mpr fun a b => h ⟨not_not.mp a,b⟩

theorem Likely.transfer (he : Likely E)
    (h : ∀ᶠ n in atTop, ∀ z, E n z → H n z) : Likely H := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => chance_nn _) ?_
  filter_upwards [h] with n hn
  exact chance_le (fun z => mt (hn z))

theorem Likely.to_one (he : Likely E) (h : ∀ᶠ n in atTop, 0 < Fintype.card (Ω n)) :
    Tendsto (fun n => chance (E n)) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub he
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [h] with n hn
  rw [chance_not (E n) hn,sub_sub_cancel]
end

abbrev Samples (α : ℝ) (ℓ n : ℕ) := Panel n ⌊α*n⌋₊ ℓ
def radius (α : ℝ) (ℓ n : ℕ) := ⌊localGamma α ℓ*n⌋₊

theorem census_whp (hl : 3 ≤ ℓ) (ha : threshold ℓ < α) :
    Likely (Ω := Samples α ℓ) (fun n z => CensusOK α (radius α ℓ n) z) := by
  have hu : Likely (Ω := Samples α ℓ) (fun _ z => Unsat (formula z)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (first_moment_limit hl ha) (Eventually.of_forall fun _ => chance_nn _) ?_
    filter_upwards [eventually_ge_atTop ℓ] with n hn
    exact first_moment_unsat _ hn
  have he : Likely (Ω := Samples α ℓ)
      (fun n z => LocalExpansion (formula z) (radius α ℓ n) ℓ) :=
    expansion_whp hl (rate_negative hl ha).1
  have hc : Likely (Ω := Samples α ℓ) (fun n z => cycleTotal z ≤ log n) := by
    unfold Likely
    simpa only [not_le] using E2 hl (rate_negative hl ha).1
  have hh : Likely (Ω := Samples α ℓ) (fun _ z => HeadOK (Rcount α ℓ) z) := E3 hl ha
  have hw : Likely (Ω := Samples α ℓ)
      (fun n z => weighted (Rcount α ℓ) 6 (radius α ℓ n) z ≤ 2*n) := by
    unfold Likely
    simpa only [not_le] using E4 hl ha (radius α ℓ)
  exact (hu.inter he).inter (hc.inter (hh.inter hw))

lemma linear_limit {b : ℝ} (h : 0 < b) :
    Tendsto (fun n : ℕ => b*n) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop h

lemma floor_limit {b : ℝ} (h : 0 < b) :
    Tendsto (fun n : ℕ => ⌊b*n⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (linear_limit h)

lemma small_log {b : ℝ} (h : 0 < b) : ∀ᶠ n : ℕ in atTop, log n ≤ b*n := by
  have ht : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_le_const h,eventually_gt_atTop 0] with n hh hn
  exact (div_le_iff₀ (by positivity : (0:ℝ)<n)).mp hh

/-- Section 5. As in the paper, all constants are chosen before n. -/
def rateR (α : ℝ) (ℓ : ℕ) :=
  min (1 / (4*((ℓ-1:ℕ)+1:ℝ))) (deltaB ℓ * localGamma α ℓ / (8*((ℓ-1:ℕ)+1:ℝ)))

lemma delta_pos (hl : 3 ≤ ℓ) : 0 < deltaB ℓ := by
  unfold deltaB
  linarith [show (3:ℝ) ≤ ℓ by exact_mod_cast hl]

lemma rate_pos (hl : 3 ≤ ℓ) (α : ℝ) : 0 < rateR α ℓ := by
  have hd := delta_pos hl
  have hg := (gamma_range α hl).1
  unfold rateR
  positivity

def fractionX (t : ℝ) := t^4 / 2

structure Tuning (α : ℝ) (ℓ : ℕ) (t : ℝ) : Prop where
  pos : 0 < t
  small : t ≤ 1
  half : 2 * fractionX t ≤ 1/2
  tail : 2 * Rcount α ℓ * t ≤ 1
  short : (shortCoeff (Rcount α ℓ)+longCoeff (Rcount α ℓ))*t ≤ α/32
  markov : loss α ℓ * fractionX t^(ℓ-1) < 1/4
  frac : fractionX t ≤ rateR α ℓ
  gain : loss α ℓ * fractionX t ≤ rateR α ℓ / 2^(ℓ-1+3)

theorem choose_tuning (hl : 3 ≤ ℓ) (ha : threshold ℓ < α) :
    ∃ t, Tuning α ℓ t := by
  have hp := (rate_negative hl ha).1
  have hr := rate_pos hl α
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hx : Tendsto fractionX (𝓝[>] (0:ℝ)) (𝓝 0) := by
    unfold fractionX
    simpa using (ht.pow 4).div_const 2
  have hm := (hx.pow (ℓ-1)).const_mul (loss α ℓ)
  rw [zero_pow (show ℓ-1 ≠ 0 by omega),mul_zero] at hm
  have htail := ht.const_mul (2*Rcount α ℓ)
  have hshort := ht.const_mul (shortCoeff (Rcount α ℓ)+longCoeff (Rcount α ℓ))
  have hhalf := hx.const_mul 2
  have hgain := hx.const_mul (loss α ℓ)
  rw [mul_zero] at htail hshort hhalf hgain
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), Tuning α ℓ t := by
    filter_upwards [self_mem_nhdsWithin,ht.eventually_le_const zero_lt_one,
      hhalf.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
      htail.eventually_le_const zero_lt_one,
      hshort.eventually_le_const (by positivity : 0 < α/32),
      hm.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),hx.eventually_le_const hr,
      hgain.eventually_le_const (by positivity : 0 < rateR α ℓ / 2^(ℓ-1+3))]
      with t ht0 h1 h2 h3 h4 h5 h6 h7
    exact ⟨ht0,h1,h2,h3,h4,h5,h6,h7⟩
  exact he.exists

lemma markov_gap {t : ℝ} (hl : 3 ≤ ℓ) (h : Tuning α ℓ t) :
    0 < fractionX t/4 - loss α ℓ * fractionX t^ℓ := by
  have hp := h.pos
  have hx : 0 < fractionX t := by unfold fractionX; positivity
  have he := mul_lt_mul_of_pos_right h.markov hx
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] at he
  linarith

end SemanticD4Core.D4
end
end

