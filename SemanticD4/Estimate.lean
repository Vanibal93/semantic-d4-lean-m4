module

public import SemanticD4Core
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

/-! ## Lemma 3, equations (8) and (9). Binomial estimates with exact constants. -/

private lemma Hpos (n k : ℕ) : 0 < H n k :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩

private lemma Hge (n k : ℕ) : n.choose k ≤ H n k := by
  rw [H, sum_range_succ]
  exact Nat.le_add_left _ _

private lemma Hle {k : ℕ} (h : 3*k ≤ n) : H n k ≤ 2*n.choose k := by
  induction k with
  | zero => simp [H]
  | succ k ih =>
    have ratio : 2 * n.choose k ≤ n.choose (k+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [Nat.choose_succ_right_eq, mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    have recH : H n (k+1) = H n k + n.choose (k+1) := sum_range_succ _ _
    rw [recH]
    specialize ih (by omega)
    omega

private lemma lower_binom {k w : ℕ} (hn : 0 < n) (hwk : 2*w ≤ k) :
    (n.choose k : ℝ) * ((k : ℝ) / (2*n))^w ≤ n.choose (k-w) := by
  induction w with
  | zero => simp
  | succ w ih =>
    let j := k - (w+1)
    have hj : k-w = j+1 := by unfold j; omega
    have recC : n.choose (k-w) * (j+1) = n.choose j * (n-j) := by
      rw [hj, Nat.choose_succ_right_eq]
    have hnat : n.choose (k-w) * k ≤ n.choose j * (2*n) := by
      calc
        _ ≤ n.choose (k-w) * (2*(j+1)) := Nat.mul_le_mul_left _ (by unfold j; omega)
        _ = 2 * (n.choose (k-w) * (j+1)) := by ring
        _ = n.choose j * (2*(n-j)) := by rw [recC]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have pos : (0 : ℝ) < 2*n := by positivity
    rw [pow_succ, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ pos]
    exact_mod_cast hnat

def bound (n k w r : ℕ) : ℝ :=
  2 * (n.choose k : ℝ) * Real.exp (-(r / 4 : ℝ) * ((k : ℝ) / (2*n))^w)

theorem error_estimate {k w : ℕ} (hw : 1 ≤ w) (hwk : 2*w ≤ k) (hkn : 3*k ≤ n) (r : ℕ) :
    (H n k : ℝ) * (1 - (H n (k-w) : ℝ) / (2 * H n k))^r ≤ bound n k w r := by
  have hn : 0 < n := by omega
  have pos : (0 : ℝ) < H n k := by exact_mod_cast Hpos n k
  have hle : (H n k : ℝ) ≤ 2 * n.choose k := by exact_mod_cast Hle hkn
  have hmono : H n (k-w) ≤ H n k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (Nat.sub_le k w)))
      (fun _ _ _ => Nat.zero_le _)
  have hmono' : (H n (k-w) : ℝ) ≤ H n k := by exact_mod_cast hmono
  let p := ((k : ℝ) / (2*n)) ^ w
  let u := (H n (k-w) : ℝ) / (2*H n k)
  have hu : 0 ≤ 1 - u := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * H n k)).mpr
    linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have low : p / 4 ≤ u := by
    unfold u
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * H n k)).mpr
    have h1 : (n.choose k : ℝ) * p ≤ n.choose (k-w) := lower_binom hn hwk
    have h2 : (n.choose (k-w) : ℝ) ≤ H n (k-w) := by exact_mod_cast Hge n (k-w)
    linarith only [mul_le_mul_of_nonneg_right hle hp, h1, h2]
  have hstep : 1 - u ≤ Real.exp (-p/4) := by
    linarith [Real.add_one_le_exp (-p/4)]
  have hpow := pow_le_pow_left₀ hu hstep r
  rw [← Real.exp_natCast_mul, show (r:ℝ) * (-p/4) = -((r:ℝ)/4) * p by ring] at hpow
  exact mul_le_mul hle hpow (pow_nonneg hu _) (by positivity)

end SemanticD4Core.D4
end
end


