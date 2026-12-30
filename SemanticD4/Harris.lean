module

public import SemanticD4.Expansion
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

open scoped Classical FinsetFamily
/-! Bernoulli subsets are bit vectors via their membership function. All sums
below are finite, including the endpoint laws p = 0 and p = 1. -/

def bits (A : Vars n) : Fin n → Bool := fun i => decide (i ∈ A)

def weight (p : ℝ) (A : Vars n) := p ^ A.card * (1-p)^(n-A.card)
def mass (p : ℝ) (E : Vars n → Prop) (A : Vars n) : ℝ := if E A then weight p A else 0
def bern (p : ℝ) (E : Vars n → Prop) := ∑ A, mass p E A
def Down (E : Vars n → Prop) := ∀ ⦃A B⦄, A ⊆ B → E B → E A

variable {p : ℝ} {E G : Vars n → Prop}

lemma weight_nn (hp : 0 ≤ p) (hq : p ≤ 1) (A : Vars n) : 0 ≤ weight p A := by
  unfold weight
  have := sub_nonneg.mpr hq
  positivity

lemma bern_nn (hp : 0 ≤ p) (hq : p ≤ 1) (E : Vars n → Prop) : 0 ≤ bern p E := by
  apply sum_nonneg
  intro A _
  exact ite_nonneg (weight_nn hp hq A) le_rfl

lemma bern_mgf (n : ℕ) (p t : ℝ) :
    ∑ A : Vars n, weight p A * t^A.card = (p*t+(1-p))^n := by
  have h := Finset.prod_add (fun _ : Fin n => p*t) (fun _ => 1-p) univ
  simp only [powerset_univ, prod_const, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_fin, mul_pow] at h
  rw [h]
  exact sum_congr rfl fun A _ => by unfold weight; ring

lemma weight_sum (n : ℕ) (p : ℝ) : ∑ A : Vars n, weight p A = 1 := by
  simpa using bern_mgf n p 1

lemma weight_pair (p : ℝ) (A B : Vars n) :
    weight p A * weight p B = weight p (A ∩ B) * weight p (A ∪ B) := by
  unfold weight
  rw [mul_mul_mul_comm, mul_mul_mul_comm (p^(_ : ℕ)) ((1-p)^(_ : ℕ)) (p^(A ∪ B).card),
      ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have h := card_union_add_card_inter A B
  have h1 := card_le_univ A
  have h2 := card_le_univ B
  have h3 := card_le_univ (A ∪ B)
  have h4 := card_le_univ (A ∩ B)
  simp only [Fintype.card_fin] at h1 h2 h3 h4
  congr 2 <;> omega

theorem harris_pair (hp : 0 ≤ p) (hq : p ≤ 1) (hE : Down E) (hG : Down G) :
    bern p E * bern p G ≤ bern p (fun A => E A ∧ G A) := by
  have hn : ∀ e : Vars n → Prop, 0 ≤ mass p e := by
    intro e A
    unfold mass
    split
    · exact weight_nn hp hq _
    · exact le_rfl
  have h := four_functions_theorem_univ (mass p E) (mass p G)
    (mass p (fun A => E A ∧ G A)) (weight p) (hn _) (hn _) (hn _) (weight_nn hp hq)
    (fun A B => ?_)
  · rw [weight_sum, mul_one] at h
    exact h
  · change _ ≤ mass p _ (A ∩ B) * weight p (A ∪ B)
    by_cases he : E A
    · by_cases hg : G B
      · have hfg : E (A ∩ B) ∧ G (A ∩ B) := And.intro (hE inter_subset_left he)
          (hG inter_subset_right hg)
        simpa [mass, he, hg, hfg.1, hfg.2] using (weight_pair p A B).le
      · rw [show mass p G B = 0 by simp [mass,hg], mul_zero]
        exact mul_nonneg (hn _ _) (weight_nn hp hq _)
    · rw [show mass p E A = 0 by simp [mass,he], zero_mul]
      exact mul_nonneg (hn _ _) (weight_nn hp hq _)

theorem harris_decreasing_prod {ι : Type} (hp : 0 ≤ p) (hq : p ≤ 1)
    (T : Finset ι) (f : ι → Vars n → Prop) (hf : ∀ i ∈ T, Down (f i)) :
    ∏ i ∈ T, bern p (f i) ≤ bern p (fun A => ∀ i ∈ T, f i A) := by
  induction T using Finset.induction_on with
  | empty => simp [bern,mass,weight_sum]
  | @insert a T ha ih =>
    simp only [forall_mem_insert] at hf ⊢
    rw [prod_insert ha]
    refine (mul_le_mul_of_nonneg_left (ih hf.2) (bern_nn hp hq _)).trans
      (harris_pair hp hq hf.1 ?_)
    exact fun _ _ hs h i hi => hf.2 i hi hs (h i hi)

theorem exp_neg_two_le {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1/2) :
    Real.exp (-2*u) ≤ 1-u := by
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*u)) (show 0 ≤ 1-u by linarith)
  nlinarith

theorem bern_cover (p : ℝ) (S : Vars n) :
    bern p (fun A => S ⊆ A) = p^S.card := by
  let g (i : Fin n) : ℝ := if i ∈ S then 0 else 1-p
  have h := Finset.prod_add (fun _ => p) g univ
  have hl : ∏ i : Fin n, (p + g i) = p^S.card := by
    rw [← prod_const]
    symm
    exact (prod_congr rfl (fun i hi => show p = p + g i by simp [g,hi])).trans
      (prod_subset (subset_univ S) (fun i _ hi => by simp [g,hi]))
  rw [hl,powerset_univ] at h
  rw [h]
  apply sum_congr rfl
  intro A _
  by_cases hS : S ⊆ A
  · have he : ∏ i ∈ univ \ A, g i = ∏ _ ∈ univ \ A, (1-p) := by
      apply prod_congr rfl
      exact fun i hi => by simp [g,show i ∉ S from fun hi' => (mem_sdiff.mp hi).2 (hS hi')]
    simp [mass, hS, he, weight, card_sdiff_of_subset (subset_univ _)]
  · obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hS
    have he : ∏ i ∈ univ \ A, g i = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i,hi'⟩) (by simp [g,hi])
    simp [mass, he, show ¬ S ⊆ A from fun h => hi' (h hi)]

theorem bern_avoid (p : ℝ) (S : Vars n) :
    bern p (fun A => ¬ S ⊆ A) = 1 - p^S.card := by
  rw [eq_sub_iff_add_eq, ← bern_cover, ← weight_sum n p]
  unfold bern
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  exact fun A _ => by by_cases h : S ⊆ A <;> simp [mass,h]

end SemanticD4Core.D4
end
end

