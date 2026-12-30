module

public import SemanticD4.Sampling

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

open scoped Classical
open Real (exp)
variable {m ℓ j v : ℕ} {α : ℝ}

theorem incidence_count (F : CNF n m) (hw : WidthLe F ℓ) (J : Blocks m) :
    2 * (neighbors F J).card ≤ (boundary F J).card + ℓ * J.card := by
  let occ (i : Fin n) := J.filter fun u => i ∈ (F u).vars
  have hsum : ∑ i ∈ neighbors F J, (occ i).card ≤ ℓ * J.card := by
    have h (i : Fin n) : (occ i).card = ∑ u ∈ J, if i ∈ (F u).vars then (1:ℕ) else 0 := by
      simp [occ]
    simp_rw [h]
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => ℓ) ?_).trans_eq (by simp [mul_comm])
    intro u _
    simp only [sum_boole,Nat.cast_id]
    exact (card_le_card (show {i ∈ neighbors F J | i ∈ (F u).vars} ⊆ (F u).vars from
      fun _ hi => (mem_filter.mp hi).2)).trans (hw u)
  have hterm (i) (hi : i ∈ neighbors F J) :
      2 ≤ (if i ∈ boundary F J then 1 else 0) + (occ i).card := by
    obtain ⟨u,hu,hv⟩ := mem_neigh.mp hi
    have h0 : u ∈ occ i := mem_filter.mpr ⟨hu,hv⟩
    have hp := card_pos.mpr (show (occ i).Nonempty from ⟨_,h0⟩)
    split
    · omega
    next h =>
      by_contra! hc
      obtain ⟨v,hv'⟩ := card_eq_one.mp (by omega : (occ i).card = 1)
      rw [hv', mem_singleton] at h0
      exact h (mem_bdry.mpr ⟨u,hu,hv,fun w hw hw' =>
        (mem_singleton.mp (hv' ▸ (show w ∈ occ i from mem_filter.mpr ⟨hw,hw'⟩) : w ∈ ({v} : Blocks m))).trans h0.symm⟩)
  have h := sum_le_sum hterm
  rw [sum_const,smul_eq_mul,mul_comm, sum_add_distrib,sum_boole,Nat.cast_id] at h
  exact h.trans (Nat.add_le_add (card_le_card (fun _ hi => (mem_filter.mp hi).2)) hsum)

/-- A single superset of size v suffices for every smaller neighborhood. -/
theorem small_neighborhood (hn : ℓ ≤ n) (m j : ℕ) (hv : v ≤ n) :
    chance (fun z : Panel n m ℓ =>
      ∃ J : Blocks m, J.card = j ∧ (neighbors (formula z) J).card ≤ v) ≤
    m.choose j * (n.choose v:ℝ) * ((v:ℝ)/n)^(ℓ*j) := by
  let P (J : Blocks m) (S : Vars n) (z : Panel n m ℓ) := neighbors (formula z) J ⊆ S
  let B (J : Blocks m) (z : Panel n m ℓ) := ∃ S ∈ powersetCard v univ, P J S z
  have h (J) (hj : J ∈ powersetCard j (univ : Blocks m)) :
      chance (B J) ≤ (n.choose v:ℝ) * ((v:ℝ)/n)^(ℓ*j) := by
    refine le_trans (chance_union (powersetCard v univ) (P J)) ?_
    refine (sum_le_sum (g := fun _ => ((v:ℝ)/n)^(ℓ*j)) ?_).trans_eq (by simp)
    intro S hS
    exact (fixed_inside hn S J).trans_eq (by rw [(mem_powersetCard.mp hj).2,
      (mem_powersetCard.mp hS).2])
  refine (chance_le ?_).trans ((chance_union (powersetCard j univ) B).trans
    ((sum_le_sum h).trans_eq (by simp [mul_assoc])))
  rintro z ⟨J,hj,hN⟩
  obtain ⟨S,hS,hu,hv'⟩ := exists_subsuperset_card_eq (subset_univ _) hN (by simpa using hv)
  exact ⟨J,mem_powersetCard.mpr ⟨subset_univ _,hj⟩,S,mem_powersetCard.mpr ⟨hu,hv'⟩,hS⟩

lemma choose_exp (n : ℕ) (hj : 0 < j) :
    (n.choose j:ℝ) ≤ (exp 1 * ((n:ℝ)/j))^j := by
  by_cases hjn : j ≤ n
  · have hn : 0 < n := by omega
    let t : ℝ := j / (n:ℝ)
    have ht : 0 < t := by unfold t; positivity
    have h : t^j * (n.choose j:ℝ) ≤ exp 1 ^ j := by
      calc
        _ ≤ (t+1)^n := by
          rw [add_pow]
          simpa only [one_pow,mul_one] using single_le_sum
            (f := fun i => t^i * (1:ℝ)^(n-i) * (n.choose i:ℝ)) (fun i _ => by positivity)
            (mem_range.mpr (Nat.lt_succ_of_le hjn))
        _ ≤ exp t ^ n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp t) _
        _ = _ := by rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul]; congr 1; unfold t; field_simp
    rw [mul_pow, show (n:ℝ)/j = t⁻¹ by simp [t],inv_pow,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < j), Nat.cast_zero]
    positivity

def censusBase (α : ℝ) (ℓ : ℕ) := exp 1 * α * (exp 1)^ℓ * (ℓ:ℝ)^ℓ
def censusK (α : ℝ) (ℓ : ℕ) := (4 * censusBase α ℓ)^8

/-- t = j/n. The negative power of t from the two choices of index sets is j+v. -/
theorem census_estimate (hα : 0 < α) (hm : (m:ℝ) ≤ α*n)
    (hj : 0 < j) (hjv : j ≤ v) (hv : v ≤ n) (hℓ : v ≤ ℓ*j) :
    m.choose j * (n.choose v:ℝ) * ((v:ℝ)/n)^(ℓ*j) ≤
    censusBase α ℓ ^ j * ((n:ℝ)/j)^(j+v) * ((j:ℝ)/n)^(ℓ*j) := by
  have hnt : 0 < n := by omega
  have hvt : 0 < v := by omega
  have hm' : (m.choose j:ℝ) ≤ (exp 1 * α * (n/j:ℝ))^j := by
    refine (choose_exp m hj).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [mul_assoc, ← mul_div_assoc α]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (by positivity)) (by positivity)
  have hn' : (n.choose v:ℝ) ≤ exp 1 ^ (ℓ*j) * ((n:ℝ)/j)^v := by
    refine (choose_exp n hvt).trans ?_
    rw [mul_pow]
    refine mul_le_mul (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (by norm_num)) hℓ)
      (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hjv)
  have hs : ((v:ℝ)/n)^(ℓ*j) ≤ ((ℓ:ℝ)*(j/n:ℝ))^(ℓ*j) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hℓ) (by positivity)
  refine (mul_le_mul (mul_le_mul hm' hn' (by positivity) (by positivity)) hs
    (by positivity) (by positivity)).trans_eq ?_
  unfold censusBase
  simp only [mul_pow,pow_add,pow_mul]
  ring

lemma census_base_ge (h : 1 ≤ α) (hl : 1 ≤ ℓ) : 1 ≤ censusBase α ℓ := by
  have h1 : 1 ≤ exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h) (one_le_pow₀ h1))
    (one_le_pow₀ (by exact_mod_cast hl))

/-- The integer deficit d = ℓj-j-v is at least one and 8d ≥ j.
Keep one factor t = j/n instead of passing to a dominated infinite series. -/
lemma deficit_estimate {C : ℝ} (hC : 1 ≤ C) (hj : 0 < j) (hn : 0 < n) (d : ℕ)
    (hd : j ≤ 8*d) (ht : (4*C)^8 * ((j:ℝ)/n) ≤ 1) :
    C^j * ((j:ℝ)/n)^d ≤ (4*C)^8 / n * (1/2:ℝ)^j := by
  let K := (4*C)^8
  let t : ℝ := (j:ℝ)/n
  have c0 : 0 < C := by linarith
  have hK : 0 < K := by unfold K; positivity
  have ht0 : 0 < t := by unfold t; positivity
  have hd' : 1 ≤ d := by omega
  have hc : (4*C)^j ≤ K^d := by
    unfold K
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) hd
  have hpow : (4*C)^j * t^d ≤ K*t := by
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ t^d)).trans ?_
    rw [← mul_pow]
    simpa only [pow_one] using pow_le_pow_of_le_one
      (mul_nonneg hK.le ht0.le) (show K*t ≤ 1 from ht) hd'
  have hj' : (j:ℝ) ≤ 2^j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  change C^j * t^d ≤ K / n * (1/2:ℝ)^j
  calc
    _ = ((4*C)^j * t^d) / 4^j := by rw [mul_pow]; field_simp
    _ ≤ (K/n * 2^j)/4^j := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply hpow.trans
      unfold t
      rw [← mul_div_assoc,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj' hK.le) (by positivity)
    _ = _ := by rw [mul_div_assoc, ← div_pow]; norm_num

def lambdaN (ℓ : ℕ) := (ℓ:ℝ) - 9/8
def deltaB (ℓ : ℕ) := (ℓ:ℝ) - 9/4
def localGamma (α : ℝ) (ℓ : ℕ) := min (1 / (ℓ:ℝ)) (1 / censusK (max 1 α) ℓ)

lemma gamma_range (α : ℝ) (hl : 3 ≤ ℓ) :
    0 < localGamma α ℓ ∧ localGamma α ℓ ≤ 1 := by
  have hC := census_base_ge (le_max_left 1 α) (by omega : 1 ≤ ℓ)
  have h0 : 0 < (ℓ:ℝ) := by positivity
  have := show 0 < censusBase (max 1 α) ℓ by linarith
  unfold localGamma censusK
  exact ⟨by positivity, (min_le_left _ _).trans
    ((div_le_iff₀ h0).mpr (by linarith [show (3:ℝ) ≤ ℓ by exact_mod_cast hl]))⟩

theorem expansion_at_size (hl : 3 ≤ ℓ) (hn : ℓ ≤ n) (hm : (m:ℝ) ≤ α*n)
    (hj : 0 < j) (hs : j ≤ ⌊localGamma α ℓ*n⌋₊) :
    chance (fun z : Panel n m ℓ => ∃ J : Blocks m, J.card = j ∧
      ((neighbors (formula z) J).card:ℝ) < lambdaN ℓ*j) ≤
    censusK (max 1 α) ℓ / n * (1/2:ℝ)^j := by
  let v := ⌊lambdaN ℓ*j⌋₊
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hℓ : (3:ℝ) ≤ ℓ := by exact_mod_cast hl
  have hlp : (0:ℝ) < ℓ := by positivity
  have hC := census_base_ge (le_max_left 1 α) (by omega : 1 ≤ ℓ)
  have hK : 0 < censusK (max 1 α) ℓ := by
    unfold censusK
    have := show 0 < censusBase (max 1 α) ℓ by linarith
    positivity
  have hj' := (show (j:ℝ) ≤ localGamma α ℓ*n from
    (Nat.cast_le.mpr hs).trans (Nat.floor_le (mul_nonneg (gamma_range α hl).1.le hp.le)))
  have hsmall : ℓ*j ≤ n := by
    have h := hj'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le)
    rw [div_mul_eq_mul_div,one_mul, le_div_iff₀ hlp,mul_comm] at h
    exact_mod_cast h
  have ht : censusK (max 1 α) ℓ * ((j:ℝ)/n) ≤ 1 := by
    have h := hj'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le)
    rw [div_mul_eq_mul_div,one_mul, le_div_iff₀ hK,mul_comm] at h
    rwa [← mul_div_assoc,div_le_one hp]
  have hpos : 0 ≤ lambdaN ℓ * j :=
    mul_nonneg (by unfold lambdaN; linarith) (by positivity)
  have hv : (v:ℝ) ≤ lambdaN ℓ * j := Nat.floor_le hpos
  unfold lambdaN at hv
  have hjv : j ≤ v := by
    apply Nat.le_floor
    unfold lambdaN
    nlinarith [mul_le_mul_of_nonneg_right hℓ (Nat.cast_nonneg (α := ℝ) j)]
  have hdef : 8*v + 9*j ≤ 8*(ℓ*j) := by
    have hdef' : 8*(v:ℝ)+9*j ≤ 8*(ℓ*(j:ℝ)) := by linarith
    exact_mod_cast hdef'
  let d := ℓ*j - (j+v)
  have he : ℓ*j = j+v+d := by unfold d; omega
  have hmn := hm.trans (mul_le_mul_of_nonneg_right (le_max_right 1 α) hp.le)
  refine (chance_le ?_).trans ((small_neighborhood hn m j (v := v) (by omega)).trans
    ((census_estimate (lt_of_lt_of_le zero_lt_one (le_max_left 1 α)) hmn hj hjv
      (by omega) (by omega)).trans ?_))
  · rintro z ⟨J,hj,hv⟩
    exact ⟨J,hj,Nat.le_floor hv.le⟩
  · have hi : ((n:ℝ)/j)^(j+v) * ((j:ℝ)/n)^(j+v) = 1 := by
      rw [← mul_pow, show (n:ℝ)/j*(j/n:ℝ) = 1 by field_simp, one_pow]
    rw [he,pow_add _ (j+v) d,← mul_assoc, mul_assoc (censusBase _ _ ^ j),hi,mul_one]
    exact deficit_estimate hC hj (by omega) d (by unfold d; omega) ht

def LocalExpansion (F : CNF n m) (s ℓ : ℕ) : Prop :=
  (∀ J : Blocks m, 1 ≤ J.card → J.card ≤ s →
    lambdaN ℓ * J.card ≤ ((neighbors F J).card:ℝ)) ∧ Expands F s (deltaB ℓ)

theorem expansion_failure_bound (hl : 3 ≤ ℓ) (hn : ℓ ≤ n) (hm : (m:ℝ) ≤ α*n)
    (hs : 1 ≤ ⌊localGamma α ℓ*n⌋₊) :
    chance (fun z : Panel n m ℓ =>
      ¬LocalExpansion (formula z) ⌊localGamma α ℓ*n⌋₊ ℓ) ≤
      2 * censusK (max 1 α) ℓ / n := by
  let s := ⌊localGamma α ℓ*n⌋₊
  let T := (range (s+1)).erase 0
  let P (j) (z : Panel n m ℓ) := ∃ J : Blocks m, J.card = j ∧
      ((neighbors (formula z) J).card:ℝ) < lambdaN ℓ*j
  have fail (z : Panel n m ℓ) (hz : ¬LocalExpansion (formula z) s ℓ) : ∃ j ∈ T, P j z := by
    by_contra bad
    have hnbr (J : Blocks m) (h : 1 ≤ J.card) (hj : J.card ≤ s) :
        lambdaN ℓ * J.card ≤ ((neighbors (formula z) J).card:ℝ) := by
      by_contra! ha
      exact bad ⟨J.card,mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩, J,rfl,ha⟩
    apply hz
    have hℓ : (3:ℝ) ≤ ℓ := by exact_mod_cast hl
    refine ⟨hnbr,hs,by unfold deltaB; linarith,fun J h hj => ?_⟩
    have hh := incidence_count (formula z) (ℓ := ℓ) (fun i => (uniform_width z i).le) J
    have h' := hnbr J h hj
    unfold deltaB
    unfold lambdaN at h'
    have h'' : 2*((neighbors (formula z) J).card:ℝ) ≤ (boundary (formula z) J).card +
        (ℓ:ℝ)*J.card := by exact_mod_cast hh
    linarith
  refine (chance_le fail).trans ((chance_union T P).trans ?_)
  let K := censusK (max 1 α) ℓ
  have hK : 0 ≤ K := by unfold K censusK; positivity
  have h (j) (hj : j ∈ T) : chance (P j) ≤ K / n * (1/2:ℝ)^j := by
    obtain ⟨h0,h1⟩ := mem_erase.mp hj
    exact expansion_at_size hl hn hm (Nat.pos_of_ne_zero h0)
      (Nat.le_of_lt_succ (mem_range.mp h1))
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  have hsum : ∑ j ∈ T, (1/2:ℝ)^j ≤ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset 0 (range (s+1)))
      (fun _ _ _ => by positivity)).trans ?_
    linarith [geom_sum_mul (1/2:ℝ) (s+1), pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (s+1)]
  exact (mul_le_mul_of_nonneg_left hsum (show 0 ≤ K / n by positivity)).trans_eq (by
    unfold K; ring)

end SemanticD4Core.D4
end
end

