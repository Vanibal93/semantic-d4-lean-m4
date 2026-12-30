module

public import SemanticD4.Tail

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

open scoped Classical
open Filter Topology Real
variable {α : ℝ} {n m ℓ j : ℕ}

/-! Section 4. Write p = t^4 so the fractional expansion threshold is
handled by an integer exponent. No estimates below require a real power. -/
variable {s : ℕ} {R t p : ℝ} {z : Panel n m ℓ}

def riskAt (z : Panel n m ℓ) (p : ℝ) (j : ℕ) :=
  ∑ J ∈ sets m j, joinInd J z * p^(boundary (formula z) J).card

lemma risk_sum (z : Panel n m ℓ) (s : ℕ) (hp : 0 ≤ p) :
    risk (formula z) s p ≤ ∑ j ∈ Ico 1 (s+1), riskAt z p j := by
  have hm (J) (hJ : J ∈ witnesses (formula z) s) : J.card ∈ Ico 1 (s+1) := by
    obtain ⟨h,h'⟩ := (mem_filter.mp hJ).2
    exact mem_Ico.mpr ⟨card_pos.mpr h.1,Nat.lt_succ_of_le h'⟩
  unfold risk
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) hm]
  refine sum_le_sum fun j _ => ?_
  let W := (witnesses (formula z) s).filter (fun J => J.card = j)
  have hw : W ⊆ sets m j := fun _ h => mem_sets.mpr (mem_filter.mp h).2
  have hf (J) (hj : J ∈ W) : joinInd J z = 1 :=
    ind_true (mem_filter.mp (mem_filter.mp hj).1).2.1
  unfold riskAt
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hw
    (fun _ _ _ => mul_nonneg (ind_nn _) (by positivity)))
  exact sum_le_sum (fun J h => by rw [hf J h,one_mul])

lemma single_risk (z : Panel n m ℓ) (hp : 0 ≤ p) :
    riskAt z p 1 ≤ m * p^ℓ := by
  unfold riskAt
  refine (sum_le_sum (g := fun _ => p^ℓ) ?_).trans_eq (by simp)
  intro J h
  obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_sets.mp h)
  rw [boundary_singleton,uniform_width]
  exact mul_le_of_le_one_left (by positivity) (ind_le _)

lemma short_boundary (z : Panel n m ℓ) (hl : 3 ≤ ℓ) {J : Blocks m}
    (hj : J.card = j) (h2 : 2 ≤ j)
    (h : ¬(neighbors (formula z) J).card + j ≤ ℓ*j) :
    ℓ+1 ≤ (boundary (formula z) J).card := by
  have hi := incidence_count (formula z) (ℓ := ℓ) (fun i => (uniform_width z i).le) J
  rw [hj] at hi
  have he : 0 ≤ ((ℓ:ℤ)-2)*(j-2:ℤ) := mul_nonneg (by omega) (by omega)
  have ht : 2*ℓ+2*j ≤ ℓ*j+4 := by
    have ht' : 2*(ℓ:ℤ)+2*j ≤ ℓ*(j:ℤ)+4 := by linarith
    exact_mod_cast ht'
  omega

lemma short_risk (z : Panel n m ℓ) (hl : 3 ≤ ℓ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h2 : 2 ≤ j) :
    riskAt z p j ≤ cycleAt j z + countZ j z * p^(ℓ+1) := by
  unfold riskAt cycleAt countZ
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro J hj
  have hN : 0 ≤ joinInd J z := ind_nn _
  by_cases h : (neighbors (formula z) J).card + j ≤ ℓ*j
  · unfold sparseFootprint
    rw [ind_true h]
    exact (mul_le_of_le_one_right hN (pow_le_one₀ hp hp')).trans
      ((ind_le _).trans (le_add_of_nonneg_right (by positivity)))
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hp'
      (short_boundary z hl (mem_sets.mp hj) h2 h)) hN).trans
      (le_add_of_nonneg_left (ind_nn _))

def shortCoeff (R : ℝ) := 2 * (∑ j ∈ Ico 2 6, R^j)
def longCoeff (R : ℝ) := 2 * (2*R)^6

theorem short_sum (hl : 3 ≤ ℓ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hR : 0 ≤ R) (hc : 5 ≤ cutoff n) (hh : HeadOK R z) :
    ∑ j ∈ Ico 2 6, riskAt z (t^4) j ≤ cycleTotal z + n * shortCoeff R * t * (t^4)^ℓ := by
  have h (j) (hj : j ∈ Ico 2 6) :
      riskAt z (t^4) j ≤ cycleAt j z + (2*n*R^j)*(t*(t^4)^ℓ) := by
    obtain ⟨h2,h6⟩ := mem_Ico.mp hj
    refine (short_risk z hl (by positivity) (pow_le_one₀ ht ht1) h2).trans
      (add_le_add le_rfl ?_)
    refine mul_le_mul (hh j (mem_range.mpr (by omega))) ?_ (by positivity) (by positivity)
    rw [pow_succ, mul_comm t]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_of_le_one ht ht1 (by decide : 1 ≤ 4)).trans_eq (pow_one _)) (by positivity)
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  unfold cycleTotal shortCoeff
  ring

lemma long_exponent (hl : 3 ≤ ℓ) (he : Expands (formula z) s (deltaB ℓ))
    {J : Blocks m} (hj : J.card = j) (h6 : 6 ≤ j) (hs : j ≤ s) :
    1 + 4*ℓ + (j-6) ≤ 4 * (boundary (formula z) J).card := by
  have h := he.bound J (by omega) (by omega)
  rw [hj,deltaB] at h
  have h' : 4*ℓ*j ≤ 4*(boundary (formula z) J).card + 9*j := by
    have h'' : 4*(ℓ:ℝ)*j ≤ 4*((boundary (formula z) J).card:ℝ)+9*j := by linarith
    exact_mod_cast h''
  have ht : 4*ℓ*6 + 12*j ≤ 4*ℓ*j+72 := by
    have hab : 0 ≤ ((ℓ:ℤ)-3)*(j-6:ℤ) := mul_nonneg (by omega) (by omega)
    have hb : 4*(ℓ:ℤ)*6 + 12*j ≤ 4*(ℓ:ℤ)*j+72 := by linarith
    exact_mod_cast hb
  omega

lemma long_risk (hl : 3 ≤ ℓ) (he : Expands (formula z) s (deltaB ℓ))
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hR : 0 < R) (htR : 2*R*t ≤ 1)
    (h6 : 6 ≤ j) (hs : j ≤ s) :
    riskAt z (t^4) j ≤ ((2*R)⁻¹)^j * countZ j z * ((2*R)^6 * t * (t^4)^ℓ) := by
  have hr : 0 < 2*R := by positivity
  have ht' : t ≤ (2*R)⁻¹ := by rw [← one_div,le_div_iff₀ hr,mul_comm]; exact htR
  unfold riskAt countZ
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro J hj
  have hb := long_exponent hl he (mem_sets.mp hj) h6 hs
  rw [← pow_mul]
  have hpow : t^(4*(boundary (formula z) J).card) ≤
      t^(1+4*ℓ) * ((2*R)⁻¹)^(j-6) := by
    refine (pow_le_pow_of_le_one ht ht1 hb).trans ?_
    rw [pow_add _ (1+4*ℓ)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' _) (by positivity)
  have hid : ((2*R)⁻¹)^(j-6) = (2*R)^6 * ((2*R)⁻¹)^j := by
    have eq : (2*R)^j = (2*R)^(j-6)*(2*R)^6 := by rw [← pow_add, Nat.sub_add_cancel h6]
    rw [inv_pow,inv_pow,eq]
    field_simp
  refine (mul_le_mul_of_nonneg_left hpow (show 0 ≤ joinInd J z from ind_nn _)).trans_eq ?_
  rw [hid,pow_add t 1,pow_mul t 4,pow_one]
  ring

theorem long_sum (hl : 3 ≤ ℓ) (he : Expands (formula z) s (deltaB ℓ))
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hR : 0 < R) (htR : 2*R*t ≤ 1)
    (hw : weighted R 6 s z ≤ 2*n) :
    ∑ j ∈ Ico 6 (s+1), riskAt z (t^4) j ≤ n * longCoeff R * t * (t^4)^ℓ := by
  refine (sum_le_sum (fun j hj => long_risk hl he ht ht1 hR htR (mem_Ico.mp hj).1
    (Nat.le_of_lt_succ (mem_Ico.mp hj).2))).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right hw (show 0 ≤ (2*R)^6*t*(t^4)^ℓ by positivity)).trans_eq
    (by unfold longCoeff; ring)

def loss (α : ℝ) (ℓ : ℕ) := (17/8:ℝ)*α*2^ℓ

lemma loss_exact (α : ℝ) (hl : 3 ≤ ℓ) : loss α ℓ = 17*2^(ℓ-3)*α := by
  have eq : (2:ℝ)^ℓ = 2^(ℓ-3)*2^3 := by rw [← pow_add,Nat.sub_add_cancel hl]
  unfold loss
  rw [eq]
  ring

def CensusOK (α : ℝ) (s : ℕ) (z : Panel n m ℓ) :=
  (Unsat (formula z) ∧ LocalExpansion (formula z) s ℓ) ∧
  cycleTotal z ≤ log n ∧ HeadOK (Rcount α ℓ) z ∧ weighted (Rcount α ℓ) 6 s z ≤ 2*n

theorem risk_bound (hl : 3 ≤ ℓ) (hm : (m:ℝ) ≤ α*n) (hs : 5 ≤ s)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hR : 0 < Rcount α ℓ) (htR : 2*Rcount α ℓ*t ≤ 1)
    (hc : (shortCoeff (Rcount α ℓ) + longCoeff (Rcount α ℓ))*t ≤ α/32)
    (hlog : log n ≤ α/32 * n * (t^4)^ℓ) (hcut : 5 ≤ cutoff n)
    (hz : CensusOK α s z) :
    2*risk (formula z) s (2*(t^4/2)) ≤ loss α ℓ * (t^4/2)^ℓ * n := by
  have h := risk_sum z s (pow_nonneg ht 4)
  rw [← sum_Ico_consecutive _ (by decide : 1 ≤ 2) (by omega : 2 ≤ s+1),
    ← sum_Ico_consecutive _ (by decide : 2 ≤ 6) (by omega : 6 ≤ s+1),
    show Ico 1 2 = ({1} : Finset ℕ) by decide, sum_singleton] at h
  have h1 := (single_risk z (pow_nonneg ht 4)).trans
    (mul_le_mul_of_nonneg_right hm (by positivity))
  have h2 := short_sum hl ht ht1 hR.le hcut hz.2.2.1
  have h3 := long_sum hl hz.1.2.2 ht ht1 hR htR hz.2.2.2
  have h4 := hz.2.1.trans hlog
  have h5 := mul_le_mul_of_nonneg_right hc (show 0 ≤ (n:ℝ)*(t^4)^ℓ by positivity)
  have h6 : loss α ℓ * (t^4/2)^ℓ * n = 17/8*α*n*(t^4)^ℓ := by
    unfold loss
    rw [div_pow]
    field_simp
  rw [h6, show 2*(t^4/2)=t^4 by ring]
  linarith only [h,h1,h2,h3,h4,h5]

end SemanticD4Core.D4
end
end

