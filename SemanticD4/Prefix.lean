module

public import SemanticD4.Harris

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

open scoped Classical FinsetFamily
open Real (exp)
variable {p x : ℝ} {E : Vars n → Prop} {k : ℕ}

def levelSet (E : Vars n → Prop) (j : ℕ) :=
  univ.filter fun A : Vars n => A.card = j ∧ E A
def freq (E : Vars n → Prop) (j : ℕ) : ℝ := ((levelSet E j).card : ℝ) / n.choose j

/-- The same one-step coupling as a random permutation prefix, by local LYM. -/
theorem freq_antitone (hE : Down E) : Antitone (freq E) := by
  apply antitone_nat_of_succ_le
  intro i
  have hs : (↑(levelSet E (i+1)) : Set (Vars n)).Sized (i+1) :=
    fun _ h => (mem_filter.mp h).2.1
  have hsub : ∂ (levelSet E (i+1)) ⊆ levelSet E i := by
    intro A h
    obtain ⟨B, hb, v, hv, rfl⟩ := mem_shadow_iff.mp h
    obtain ⟨ht,he⟩ := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [card_erase_of_mem hv,ht,Nat.add_sub_cancel],
      hE (erase_subset _ _) he⟩
  have h := local_lubell_yamamoto_meshalkin_inequality_div (𝕜 := ℝ) (Nat.succ_ne_zero i) hs
  rw [Fintype.card_fin, Nat.succ_sub_one] at h
  exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub)
    (Nat.cast_nonneg _))

lemma bern_layer_le (hp : 0 ≤ p) (hq : p ≤ 1) (hE : Down E) (k : ℕ) :
    bern p E ≤ bern p (fun A : Vars n => A.card < k) + freq E k := by
  let L (j : ℕ) := univ.filter fun A : Vars n => A.card = j
  have fib (f : Vars n → ℝ) : ∑ j ∈ range (n+1), ∑ A ∈ L j, f A = ∑ A, f A := by
    exact sum_fiberwise_of_maps_to (g := Finset.card) (fun i _ => mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using card_le_univ i))) f
  let G (A : Vars n) := A.card < k
  suffices bern p E ≤ ∑ A : Vars n, (mass p G A + freq E k * weight p A) by
    simpa only [sum_add_distrib, ← mul_sum, weight_sum, mul_one, bern, G] using this
  unfold bern
  rw [← fib, ← fib (fun A => mass p G A + freq E k * weight p A)]
  refine sum_le_sum fun j hj => ?_
  have hfn : 0 ≤ freq E k := by unfold freq; positivity
  by_cases hjk : j < k
  · apply sum_le_sum
    intro A hA
    have hG : G A := by unfold G; rw [(mem_filter.mp hA).2]; exact hjk
    have hw := weight_nn hp hq A
    have hw' := mul_nonneg hfn hw
    unfold mass
    simp only [ite_eq_left hG]
    split <;> linarith
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  let z := p^j * (1-p)^(n-j)
  have hz : 0 ≤ z := by have := sub_nonneg.mpr hq; unfold z; positivity
  have hw (A) (h : A ∈ L j) : weight p A = z := by simp [weight,(mem_filter.mp h).2,z]
  have hleft : ∑ A ∈ L j, mass p E A = (levelSet E j).card * z := by
    unfold mass
    rw [← sum_filter, show (L j).filter E = levelSet E j from filter_filter _ _ _]
    rw [sum_congr rfl (g := fun _ => z) (fun A ha => hw A
      (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.1⟩))]
    simp
  have hc : (L j).card = n.choose j := by
    rw [show L j = powersetCard j (univ : Vars n) by ext; simp [L]]
    simp
  rw [hleft]
  have hn : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hjn
  have hr := (div_le_iff₀ hn).mp (freq_antitone hE (le_of_not_gt hjk))
  refine (mul_le_mul_of_nonneg_right hr hz).trans ?_
  rw [mul_assoc, ← hc, ← nsmul_eq_mul, ← sum_const, mul_sum]
  refine sum_le_sum fun A ha => ?_
  rw [hw A ha]
  apply le_add_of_nonneg_left
  unfold mass
  split
  · exact weight_nn hp hq A
  · exact le_rfl

lemma two_exp_small : (2:ℝ) ≤ exp (3/4) := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/32+1) (Real.add_one_le_exp (3/32)) 8
  rw [← Real.exp_natCast_mul, show ((8:ℕ):ℝ)*(3/32)=3/4 by norm_num] at h
  exact le_trans (by norm_num) h

/-- Markov applied to 2^{-Y}, Y the random subset size. -/
theorem prefix_tail (hx : 0 ≤ x) (hx' : 2*x ≤ 1) (hk : (k:ℝ) ≤ x*n) :
    bern (2*x) (fun A : Vars n => A.card < k) ≤ exp (-x*n/4) := by
  have h0 : 0 ≤ 2*x := by positivity
  calc
    _ ≤ (2:ℝ)^k * ∑ A : Vars n, weight (2*x) A * (1/2:ℝ)^A.card := by
      rw [mul_sum]
      apply sum_le_sum
      intro A _
      rw [mul_left_comm]
      have hw := weight_nn h0 hx' A
      unfold mass
      split
      next h =>
        apply le_mul_of_one_le_right hw
        rw [one_div,inv_pow, ← div_eq_mul_inv]
        exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (le_of_lt h))
      · positivity
    _ = (2:ℝ)^k * (1-x)^n := by rw [bern_mgf,show 2*x*(1/2)+(1-2*x)=1-x by ring]
    _ ≤ exp (3/4)^k * exp (-x)^n := by
      apply mul_le_mul (pow_le_pow_left₀ (by norm_num) two_exp_small k)
        (pow_le_pow_left₀ (by linarith : 0 ≤ 1-x) (by linarith [Real.add_one_le_exp (-x)]) n)
        (pow_nonneg (by linarith) _) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add,Real.exp_le_exp]
      linarith

/-- Explicit finite cutoff in the last step of the extraction. -/
theorem monotone_prefix_extraction (hE : Down E) (hx : 0 ≤ x) (hx' : 2*x ≤ 1)
    (A : ℝ) (ℓ : ℕ) (hb : exp (-A*x^ℓ*n) ≤ bern (2*x) E)
    (hn : 1 ≤ (x/4-A*x^ℓ)*n) :
    (1/2:ℝ)*exp (-A*x^ℓ*n) ≤ freq E ⌊x*n⌋₊ := by
  have ht := prefix_tail hx hx' (Nat.floor_le (show 0 ≤ x*n by positivity))
  have hu := hb.trans (bern_layer_le (by positivity) hx' hE ⌊x*n⌋₊)
  have hv : 2*exp (-x*n/4) ≤ exp (-A*x^ℓ*n) := by
    have h1 := Real.add_one_le_exp ((x/4-A*x^ℓ)*n)
    refine (mul_le_mul_of_nonneg_right (show 2 ≤ exp ((x/4-A*x^ℓ)*n) by linarith)
      (Real.exp_pos (-x*n/4)).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  linarith

end SemanticD4Core.D4
end
end

