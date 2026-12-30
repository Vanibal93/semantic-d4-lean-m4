module

public import SemanticD4.Counts

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

open scoped Classical
open Filter Topology Real
variable {α : ℝ} {n m ℓ j : ℕ}

def weighted (R : ℝ) (a s : ℕ) (z : Panel n m ℓ) :=
  ∑ j ∈ Ico a (s+1), ((2*R)⁻¹)^j * countZ j z

lemma weighted_nn {R : ℝ} (hR : 0 ≤ R) (a s : ℕ) (z : Panel n m ℓ) :
    0 ≤ weighted R a s z :=
  sum_nonneg fun j _ => mul_nonneg (by positivity) (countZ_nn j z)

lemma half_tail (a b : ℕ) :
    ∑ j ∈ Ico a b, (1/2:ℝ)^j ≤ (1/2:ℝ)^a * 2 := by
  rw [sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [geom_sum_mul (1/2:ℝ) (b-a),pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (b-a)]

lemma weighted_avg (hl : 3 ≤ ℓ) (ha : threshold ℓ < α) (hn : ℓ ≤ n)
    (hm : (m:ℝ) ≤ α*n) (s : ℕ) :
    avg (weighted (n:=n) (m:=m) (ℓ:=ℓ) (Rcount α ℓ) (cutoff n+1) s) ≤
      n * (1/2:ℝ)^cutoff n := by
  let R := Rcount α ℓ
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one (R_ge hl ha)
  have h (j) (_ : j ∈ Ico (cutoff n + 1) (s+1)) :
      avg (fun z : Panel n m ℓ => ((2*R)⁻¹)^j * countZ j z) ≤ n * (1/2:ℝ)^j := by
    rw [avg_mul]
    refine (mul_le_mul_of_nonneg_left (mean_bound (rate_negative hl ha).1 hn hl hm j)
      (show 0 ≤ ((2*R)⁻¹)^j by positivity)).trans_eq ?_
    change ((2*R)⁻¹)^j * ((n:ℝ)*R^j) = _
    rw [mul_left_comm,← mul_pow,show (2*R)⁻¹*R = 1/2 by field_simp]
  unfold weighted
  rw [avg_sum _ (fun j z => ((2*R)⁻¹)^j * countZ j z)]
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  exact (half_tail _ _).trans_eq (by rw [pow_succ];ring)

theorem weighted_split {R : ℝ} {z : Panel n m ℓ} (s : ℕ) (hR : 0 < R)
    (hc : 5 ≤ cutoff n) (hh : HeadOK R z)
    (ht : weighted R (cutoff n+1) s z ≤ n) :
    weighted R 6 s z ≤ 2*n := by
  have hhead : weighted R 6 (cutoff n) z ≤ n := by
    have h (j) (hj : j ∈ Ico 6 (cutoff n+1)) :
        ((2*R)⁻¹)^j * countZ j z ≤ (2*n:ℝ)*(1/2:ℝ)^j := by
      refine (mul_le_mul_of_nonneg_left (hh j (mem_range.mpr (mem_Ico.mp hj).2))
        (by positivity : 0 ≤ ((2*R)⁻¹)^j)).trans_eq ?_
      rw [mul_left_comm,← mul_pow,show (2*R)⁻¹*R = 1/2 by field_simp]
    refine (sum_le_sum h).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (half_tail _ _) (show (0:ℝ) ≤ 2*n by positivity)).trans ?_
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  by_cases hs : cutoff n ≤ s
  · have he : weighted R 6 (cutoff n) z + weighted R (cutoff n+1) s z = weighted R 6 s z :=
      sum_Ico_consecutive _ (by omega) (by omega)
    linarith
  · have hmono : weighted R 6 s z ≤ weighted R 6 (cutoff n) z :=
      sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega))
        (fun _ _ _ => mul_nonneg (by positivity) (countZ_nn _ _))
    linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem E4 (hl : 3 ≤ ℓ) (ha : threshold ℓ < α) (s : ℕ → ℕ) :
    Tendsto (fun n : ℕ => chance (fun z : Panel n ⌊α*n⌋₊ ℓ =>
      2*(n:ℝ) < weighted (Rcount α ℓ) 6 (s n) z)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 1 / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim := (E3 hl ha).add ht
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => chance_nn _) ?_
  filter_upwards [cutoff_eventually,eventually_ge_atTop ℓ,(tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)] with n hc hn hlog
  let R := Rcount α ℓ
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one (R_ge hl ha)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let T := weighted (n:=n) (m:=⌊α*n⌋₊) (ℓ:=ℓ) R (cutoff n + 1) (s n)
  have h : chance (fun z => (n:ℝ) < T z) ≤ 1 / log n := by
    have hpos := (rate_negative hl ha).1
    refine (finite_markov T (weighted_nn hr.le _ _) hn0).trans
      ((div_le_div_of_nonneg_right (weighted_avg hl ha hn (Nat.floor_le (by positivity)) (s n)) hn0.le).trans ?_)
    rw [mul_div_cancel_left₀ _ hn0.ne',div_pow,one_pow]
    exact div_le_div_of_nonneg_left zero_le_one
      (lt_of_lt_of_le zero_lt_one hlog) (cutoff_bound hlog).1
  refine (chance_le ?_).trans ((chance_or _ _).trans (add_le_add le_rfl h))
  intro z hz
  by_cases hh : HeadOK R z
  · exact Or.inr (lt_of_not_ge (fun ht => hz.not_ge (weighted_split (s n) hr hc hh ht)))
  · exact Or.inl hh

end SemanticD4Core.D4
end
end

