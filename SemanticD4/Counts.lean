module

public import SemanticD4.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

open scoped Classical
open Filter Topology Real
variable {α : ℝ} {n m ℓ j : ℕ}

/-! Section 3, short incidence cycles. We also count any disconnected sets
meeting the same deficit test, which only enlarges the exceptional set. -/

def sparseFootprint (j : ℕ) (J : Blocks m) (z : Panel n m ℓ) :=
  ind ((neighbors (formula z) J).card + j ≤ ℓ*j)

def cycleAt (j : ℕ) (z : Panel n m ℓ) := ∑ J ∈ sets m j, sparseFootprint j J z
def cycleTotal (z : Panel n m ℓ) := ∑ j ∈ Ico 2 6, cycleAt j z

lemma cycleAt_nn (j : ℕ) (z : Panel n m ℓ) : 0 ≤ cycleAt j z :=
  sum_nonneg fun _ _ => ind_nn _

lemma cycle_mean (ha : 0 < α) (hl : 3 ≤ ℓ) (hn : 5*ℓ ≤ n)
    (hm : (m:ℝ) ≤ α*n) (hj : j ∈ Ico 2 6) :
    avg (cycleAt (n:=n) (m:=m) (ℓ:=ℓ) j) ≤ censusBase α ℓ^j := by
  obtain ⟨h2,h6⟩ := mem_Ico.mp hj
  have hj0 : 0 < j := by omega
  have hn0 : 0 < n := by omega
  let v := ℓ*j-j
  have lower := Nat.mul_le_mul_right j hl
  have upper := Nat.mul_le_mul_left ℓ (show j ≤ 5 by omega)
  have hjv : j ≤ v := by unfold v; omega
  have hv : v ≤ n := by unfold v; omega
  have he : j+v = ℓ*j := by unfold v; omega
  let P (J : Blocks m) (S : Vars n) (z : Panel n m ℓ) := neighbors (formula z) J ⊆ S
  have h (J) (hh : J ∈ sets m j) :
      avg (sparseFootprint (n:=n) (ℓ:=ℓ) j J) ≤ (n.choose v:ℝ) * ((v:ℝ)/n)^(ℓ*j) := by
    unfold sparseFootprint
    rw [avg_ind]
    refine (chance_le ?_).trans ((chance_union (powersetCard v univ) (P J)).trans ?_)
    · intro z hz
      obtain ⟨S,hS,hu,hv'⟩ := exists_subsuperset_card_eq (subset_univ _)
        (show (neighbors (formula z) J).card ≤ v by omega) (by simpa using hv)
      exact ⟨S,mem_powersetCard.mpr ⟨hu,hv'⟩,hS⟩
    · refine (sum_le_sum (g := fun _ => ((v:ℝ)/n)^(ℓ*j)) ?_).trans_eq (by simp)
      intro S hS
      exact (fixed_inside (by omega : ℓ ≤ n) S J).trans_eq
        (by rw [(mem_powersetCard.mp hS).2,mem_sets.mp hh])
  unfold cycleAt
  rw [avg_sum _ (sparseFootprint j)]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,sets_card,← mul_assoc]
  refine (census_estimate ha hm hj0 hjv hv (by omega)).trans_eq ?_
  rw [he,mul_assoc,← mul_pow, show (n:ℝ)/j*(j/n:ℝ) = 1 by field_simp,one_pow,mul_one]

theorem E2 (hl : 3 ≤ ℓ) (ha : 0 < α) :
    Tendsto (fun n : ℕ => chance (fun z : Panel n ⌊α*n⌋₊ ℓ => log n < cycleTotal z))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (∑ j ∈ Ico 2 6, censusBase α ℓ^j) / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => chance_nn _) ?_
  filter_upwards [eventually_ge_atTop (5*ℓ)] with n hn
  have hlog := log_pos (show (1:ℝ) < n by exact_mod_cast (by omega : 1 < n))
  refine (finite_markov _ (fun z => sum_nonneg fun j _ => cycleAt_nn j z) hlog).trans
    (div_le_div_of_nonneg_right ?_ hlog.le)
  rw [avg_sum _ cycleAt]
  exact sum_le_sum fun _ hj => cycle_mean ha hl hn (Nat.floor_le (by positivity)) hj

lemma density_one (hl : 3 ≤ ℓ) (ha : threshold ℓ < α) : 1 ≤ α := by
  have h0 : (2:ℝ) ≤ 2^ℓ := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ ℓ by omega)
  have hq : (2:ℝ)⁻¹ ≤ satFactor ℓ := by
    unfold satFactor
    have h := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num : (0:ℝ) < 2) h0)
    norm_num at h ⊢
    linarith
  have hh := log_le_log (by norm_num) hq
  rw [log_inv] at hh
  have hneg := log_neg (factor_range hl).1 (factor_range hl).2
  exact le_trans (show 1 ≤ threshold ℓ by
    rw [threshold,le_div_iff₀ (by linarith)]; linarith) ha.le

lemma R_ge (hl : 3 ≤ ℓ) (ha : threshold ℓ < α) : 1 ≤ Rcount α ℓ := by
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by norm_num)) (density_one hl ha)
  · exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ ℓ))

def cutoff (n : ℕ) := ⌈logb 2 (log n)⌉₊

lemma cutoff_eventually : ∀ᶠ n : ℕ in atTop, 5 ≤ cutoff n := by
  have t := (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [t.eventually (eventually_ge_atTop 5)] with n h
  have hh : (5:ℝ) ≤ (cutoff n:ℝ) := le_trans h (Nat.le_ceil _)
  exact_mod_cast hh

lemma cutoff_bound (h : 1 ≤ log n) :
    log n ≤ (2:ℝ)^cutoff n ∧ (2:ℝ)^cutoff n ≤ 2*log n := by
  have hp : 0 < log n := by linarith
  unfold cutoff
  rw [← Real.rpow_natCast]
  constructor
  · exact (logb_le_iff_le_rpow (by norm_num) hp).mp (Nat.le_ceil _)
  · have he := (Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1:ℝ)<2) h)).le
    refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) he).trans_eq ?_
    rw [rpow_add (by norm_num : (0:ℝ) < 2),rpow_one,
      rpow_logb (by norm_num) (by norm_num) hp,mul_comm]

def HeadOK (R : ℝ) (z : Panel n m ℓ) :=
  ∀ j ∈ range (cutoff n + 1), countZ j z ≤ 2*n*R^j

lemma head_bound (hl : 3 ≤ ℓ) (ha : threshold ℓ < α) (hn : ℓ ≤ n)
    (hm : (m:ℝ) ≤ α*n) (hlog : 1 ≤ log n) :
    chance (fun z : Panel n m ℓ => ¬ HeadOK (Rcount α ℓ) z) ≤
      144 * (log n)^4 / n := by
  let P (j : ℕ) (z : Panel n m ℓ) := 2*n*Rcount α ℓ^j < countZ j z
  have hbad (z : Panel n m ℓ) (h : ¬HeadOK (Rcount α ℓ) z) :
      ∃ j ∈ range (cutoff n+1), P j z := by
    unfold HeadOK at h
    push Not at h
    exact h
  have h (j) (_hj : j ∈ range (cutoff n+1)) : chance (P j) ≤ 9^j * (n:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact count_failure (rate_negative hl ha).1 hn hl hm (R_ge hl ha) j
  refine (chance_le hbad).trans ((chance_union _ P).trans ((sum_le_sum h).trans ?_))
  rw [← sum_mul,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hp : 0 ≤ ∑ j ∈ range (cutoff n+1), (9:ℝ)^j := sum_nonneg fun _ _ => by positivity
  have g := geom_sum_mul (9:ℝ) (cutoff n+1)
  rw [pow_succ] at g
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9) (by norm_num : (9:ℝ) ≤ 2^4)
    (cutoff n)
  rw [← pow_mul,mul_comm 4, pow_mul] at h1
  have h2 := pow_le_pow_left₀ (by positivity) (cutoff_bound hlog).2 4
  linarith

theorem E3 (hl : 3 ≤ ℓ) (ha : threshold ℓ < α) :
    Tendsto (fun n : ℕ => chance (fun z : Panel n ⌊α*n⌋₊ ℓ =>
      ¬ HeadOK (Rcount α ℓ) z)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 144 * (log n)^4 / n) atTop (𝓝 0) := by
    have t := (tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, mul_div_assoc] using (t.const_mul 144)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => chance_nn _) ?_
  have hpos := (rate_negative hl ha).1
  filter_upwards [eventually_ge_atTop ℓ,(tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)] with n hn ht
  exact head_bound hl ha hn (Nat.floor_le (by positivity)) ht

end SemanticD4Core.D4
end
end

