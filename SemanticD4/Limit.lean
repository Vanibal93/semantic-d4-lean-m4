module

public import SemanticD4.Neighborhood
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

open Filter Topology Real
open scoped Classical
variable {α : ℝ} {ℓ : ℕ}

def threshold (ℓ : ℕ) := log 2 / (-log (satFactor ℓ))

lemma factor_range (hl : 3 ≤ ℓ) : 0 < satFactor ℓ ∧ satFactor ℓ < 1 := by
  have h : (1:ℝ) < 2^ℓ := one_lt_pow₀ (by norm_num) (by omega)
  unfold satFactor
  constructor
  · exact sub_pos.mpr ((div_lt_one (by positivity)).mpr h)
  · exact sub_lt_self 1 (by positivity)

lemma rate_negative (hl : 3 ≤ ℓ) (h : threshold ℓ < α) :
    0 < α ∧ log 2 + α * log (satFactor ℓ) < 0 := by
  have hl0 := log_neg (factor_range hl).1 (factor_range hl).2
  unfold threshold at h
  have hpos := log_pos (by norm_num : (1:ℝ) < 2)
  exact ⟨(div_pos hpos (neg_pos.mpr hl0)).trans h,by
    rw [div_lt_iff₀ (neg_pos.mpr hl0)] at h
    linarith⟩

theorem first_moment_limit (hl : 3 ≤ ℓ) (h : threshold ℓ < α) :
    Tendsto (fun n : ℕ => (2:ℝ)^n * satFactor ℓ ^ ⌊α*n⌋₊) atTop (𝓝 0) := by
  let q := satFactor ℓ
  have h0 : 0 < q := (factor_range hl).1
  have h1 : q < 1 := (factor_range hl).2
  let b := log 2 + α*log q
  have hb : b < 0 := (rate_negative hl h).2
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos b).le
    (exp_lt_one_iff.mpr hb)).div_const q
  rw [zero_div] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun n => mul_nonneg (by positivity) (pow_nonneg h0.le _))
  refine Eventually.of_forall fun n => ?_
  change 2^n * q^⌊α*n⌋₊ ≤ exp b^n / q
  rw [le_div_iff₀ h0,← exp_natCast_mul]
  have hc := mul_le_mul_of_nonpos_right (Nat.lt_floor_add_one (α*n)).le (log_neg h0 h1).le
  calc
    _ = exp (n*log 2 + (⌊α*n⌋₊:ℝ)*log q + log q) := by
      rw [exp_add,exp_add,exp_natCast_mul,exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2),exp_log h0]
    _ ≤ _ := by rw [exp_le_exp]; unfold b; linarith

lemma eventually_radius (hl : 3 ≤ ℓ) (α : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊localGamma α ℓ*n⌋₊ := by
  have hg := (gamma_range α hl).1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (1 / localGamma α ℓ))] with n hn
  apply Nat.le_floor
  rw [Nat.cast_one,mul_comm]
  exact (div_le_iff₀ hg).mp hn

theorem expansion_whp (hl : 3 ≤ ℓ) (ha : 0 < α) :
    Tendsto (fun n : ℕ => chance (fun z : Panel n ⌊α*n⌋₊ ℓ =>
      ¬ LocalExpansion (formula z) ⌊localGamma α ℓ*n⌋₊ ℓ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 2*censusK (max 1 α) ℓ / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => chance_nn _) ?_
  filter_upwards [eventually_radius hl α,eventually_ge_atTop ℓ] with n hs hn
  exact expansion_failure_bound hl hn (Nat.floor_le (by positivity)) hs

/-- Lemma 4 for the exact product space, without conditioning on unsatisfiability. -/
theorem unsat_and_expansion (hl : 3 ≤ ℓ) (ha : threshold ℓ < α) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Tendsto (fun n : ℕ => chance (fun z : Panel n ⌊α*n⌋₊ ℓ =>
        Unsat (formula z) ∧ LocalExpansion (formula z) ⌊γ*n⌋₊ ℓ)) atTop (𝓝 1) := by
  refine ⟨_, (gamma_range α hl).1,(gamma_range α hl).2,?_⟩
  let Good (n : ℕ) (z : Panel n ⌊α*n⌋₊ ℓ) :=
    Unsat (formula z) ∧ LocalExpansion (formula z) ⌊localGamma α ℓ*n⌋₊ ℓ
  have ht := (first_moment_limit hl ha).add (expansion_whp hl (rate_negative hl ha).1)
  rw [zero_add] at ht
  have hb : Tendsto (fun n => chance (fun z => ¬ Good n z)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => chance_nn _) ?_
    filter_upwards [eventually_ge_atTop ℓ] with n hn
    refine (chance_le ?_).trans ((chance_or (fun z : Panel n ⌊α*n⌋₊ ℓ => ¬ Unsat (formula z))
      (fun z => ¬LocalExpansion (formula z) ⌊localGamma α ℓ*n⌋₊ ℓ)).trans
        (add_le_add (first_moment_unsat _ hn) le_rfl))
    exact fun z h => or_iff_not_imp_left.mpr fun hu he => h ⟨not_not.mp hu,he⟩
  have hf := (tendsto_const_nhds (x := (1:ℝ))).sub hb
  rw [sub_zero] at hf
  apply hf.congr'
  filter_upwards [eventually_ge_atTop ℓ] with n hn
  change 1-chance (fun z => ¬ Good n z) = chance (Good n)
  rw [chance_not (Good n) (panel_pos _ hn),sub_sub_cancel]

end SemanticD4Core.D4
end
end

