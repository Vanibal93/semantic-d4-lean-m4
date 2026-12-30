module

public import SemanticD4.Algebra
public import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

/-! ## Section 1.1. Finite elimination in the squarefree basis -/

abbrev Support (n : ℕ) := Finset (Fin n)
abbrev Space (n : ℕ) := Submodule (ZMod 2) (BoolFn n)

theorem mon_independent (n : ℕ) : LinearIndependent (ZMod 2) (@mon n) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f h s
  by_contra hs
  let P := univ.filter (fun t : Support n => f t ≠ 0)
  obtain ⟨A,ha,hmin⟩ := P.exists_min_image Finset.card
    ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  let x : Cube n := fun i => decide (i ∈ A)
  have e := congrFun h x
  rw [Finset.sum_apply, sum_eq_single A] at e
  · have eva : mon A x = 1 := by simp [mon, x]
    apply (mem_filter.mp ha).2
    simpa only [Pi.smul_apply, eva, smul_eq_mul, mul_one, Pi.zero_apply] using e
  · intro B _ hne
    by_cases h0 : f B = 0
    · simp [h0]
    have ns : ¬B ⊆ A := by
      intro sub
      exact hne (eq_of_subset_of_card_le sub
        (hmin B (mem_filter.mpr ⟨mem_univ _,h0⟩)))
    have evb : mon B x = 0 := by
      apply ite_eq_right
      intro all
      exact ns (fun i hi => of_decide_eq_true (all i hi))
    rw [Pi.smul_apply, evb, smul_zero]
  · simp

def squareBasis (n : ℕ) : Basis (Support n) (ZMod 2) (BoolFn n) :=
  basisOfLinearIndependentOfCardEqFinrank (mon_independent n) (by
    simp [BoolFn, Cube, Fintype.card_finset])

lemma basis_coe (n : ℕ) : ⇑(squareBasis n) = @mon n :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

def extendMon (f : Support n → BoolFn n) := (squareBasis n).constr (ZMod 2) f

@[simp] lemma extendMon_apply (f : Support n → BoolFn n) (A : Support n) :
    extendMon f (mon A) = f A := by
  rw [← basis_coe n]
  exact Basis.constr_basis _ _ _ _

lemma all_mon (p : BoolFn n) : p ∈ span (ZMod 2) (Set.range (@mon n)) := by
  rw [← basis_coe n, Basis.span_eq]
  exact Submodule.mem_top

/-- Graded colex, with an injective tie-breaker. -/
def ordKey (A : Support n) := toLex (A.card, toColex A)

lemma ord_inj : Function.Injective (@ordKey n) := by
  intro s t e
  exact toColex.injective (congrArg (fun p => (ofLex p).2) e)

lemma ord_degree {A B : Support n} (h : ordKey A < ordKey B) : A.card ≤ B.card := by
  rcases Prod.Lex.lt_iff.mp h with h | h
  · exact le_of_lt h
  · exact le_of_eq h.1

lemma ord_sub {A B : Support n} (h : A ⊆ B) : ordKey A ≤ ordKey B := by
  rcases h.eq_or_ssubset with h | h
  · exact le_of_eq (congrArg _ h)
  exact le_of_lt (Prod.Lex.lt_iff.mpr (.inl (card_lt_card h)))

def earlierSpan (A : Support n) : Space n :=
  span (ZMod 2) (mon '' {B | ordKey B < ordKey A})

/-- No element of I has leading monomial X_A. -/
def Standard (I : Space n) (A : Support n) : Prop :=
  ¬∃ p ∈ earlierSpan A, mon A - p ∈ I

def remSpace (I : Space n) : Space n :=
  span (ZMod 2) (mon '' {A | Standard I A})

private lemma finite_unique (I : Space n) (S : Finset (Support n))
    (hs : ∀ A ∈ S, Standard I A) (p : BoolFn n)
    (hp : p ∈ span (ZMod 2) (mon '' (↑S : Set (Support n)))) (hi : p ∈ I) : p = 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing p
  · rename_i S ih
    rcases S.eq_empty_or_nonempty with h | h
    · simpa [h] using hp
    obtain ⟨A,hA,hm⟩ := S.exists_max_image ordKey h
    have rep : (↑S : Set (Support n)) = insert A (↑(S.erase A) : Set (Support n)) := by
      rw [← Finset.coe_insert, insert_erase hA]
    rw [rep, Set.image_insert_eq, Submodule.mem_span_insert] at hp
    obtain ⟨a,q,hq,e⟩ := hp
    rcases bit a with z | z
    · rw [z, zero_smul, zero_add] at e
      subst p
      exact ih (S.erase A) (erase_ssubset hA)
        (fun t ht => hs t (mem_of_mem_erase ht)) q hq hi
    rw [z, one_smul] at e
    exfalso
    apply hs A hA
    have sub : span (ZMod 2) (mon '' (↑(S.erase A) : Set (Support n))) ≤ earlierSpan A := by
      apply span_mono
      apply Set.image_mono
      intro t ht
      have ht' := mem_erase.mp (show t ∈ S.erase A from ht)
      exact lt_of_le_of_ne (hm t ht'.2) (fun ee => ht'.1 (ord_inj ee))
    exact ⟨-q, neg_mem (sub hq), by rw [sub_neg_eq_add, ← e]; exact hi⟩

theorem normal_unique {I : Space n} {p q : BoolFn n}
    (hp : p ∈ remSpace I) (hq : q ∈ remSpace I) (he : p-q ∈ I) : p = q := by
  classical
  apply sub_eq_zero.mp
  let S := univ.filter (Standard I)
  have co : (↑S : Set (Support n)) = {A | Standard I A} := by ext; simp [S]
  exact finite_unique I S (fun _ h => (mem_filter.mp h).2) _
    (by rw [co]; exact sub_mem hp hq) he

/-- Reduce an initial column by earlier columns. Both the remainder and its
degree bound are inherited under the span operations. -/
lemma reduce_exists (I : Space n) (A : Support n) :
    ∃ q ∈ remSpace I, q ∈ degLe n A.card ∧ mon A - q ∈ I := by
  classical
  have wf : WellFounded (fun a b : Support n => ordKey a < ordKey b) := by
    let : IsTrans _ (fun a b : Support n => ordKey a < ordKey b) :=
      ⟨fun _ _ _ h₁ h₂ => lt_trans h₁ h₂⟩
    let : Std.Irrefl (fun a b : Support n => ordKey a < ordKey b) := ⟨fun _ => lt_irrefl _⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction A using wf.induction with
  | h A ih =>
    by_cases hs : Standard I A
    · exact ⟨mon A, subset_span ⟨A,hs,rfl⟩, mon_mem le_rfl, by simp⟩
    obtain ⟨p,hp,he⟩ := not_not.mp hs
    have aux (x : BoolFn n) (hx : x ∈ earlierSpan A) :
        ∃ q ∈ remSpace I, q ∈ degLe n A.card ∧ x - q ∈ I := by
      unfold earlierSpan at hx
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨B,hB,rfl⟩ := h
        obtain ⟨q,hq,dq,eq⟩ := ih B hB
        exact ⟨q,hq,deg_mono (ord_degree hB) dq,eq⟩
      | zero => exact ⟨0,zero_mem _,zero_mem _,by simp⟩
      | add x y _ _ h₁ h₂ =>
        obtain ⟨q,hq,dq,eq⟩ := h₁
        obtain ⟨v,hv,dv,ev⟩ := h₂
        exact ⟨q+v,add_mem hq hv,add_mem dq dv,by rw [add_sub_add_comm]; exact add_mem eq ev⟩
      | smul r x _ h =>
        obtain ⟨q,hq,dq,eq⟩ := h
        exact ⟨r • q,Submodule.smul_mem _ _ hq,Submodule.smul_mem _ _ dq,
          by rw [← smul_sub]; exact Submodule.smul_mem _ _ eq⟩
    obtain ⟨q,hq,dq,eq⟩ := aux p hp
    exact ⟨q,hq,dq,by simpa only [sub_add_sub_cancel] using add_mem he eq⟩

def NF (I : Space n) : BoolFn n →ₗ[ZMod 2] BoolFn n :=
  extendMon fun A => Classical.choose (reduce_exists I A)

lemma NF_on_mon (I : Space n) (A : Support n) :
    NF I (mon A) ∈ remSpace I ∧ NF I (mon A) ∈ degLe n A.card ∧
      mon A - NF I (mon A) ∈ I := by
  simp only [NF, extendMon_apply]
  exact Classical.choose_spec (reduce_exists I A)

lemma NF_spec (I : Space n) (p : BoolFn n) :
    NF I p ∈ remSpace I ∧ p - NF I p ∈ I := by
  have hp := all_mon p
  induction hp using Submodule.span_induction with
  | mem x h =>
    obtain ⟨A,rfl⟩ := h
    exact ⟨(NF_on_mon I A).1,(NF_on_mon I A).2.2⟩
  | zero => simp
  | add x y _ _ h₁ h₂ =>
    rw [map_add, add_sub_add_comm]
    exact ⟨add_mem h₁.1 h₂.1, add_mem h₁.2 h₂.2⟩
  | smul r x _ h =>
    rw [map_smul, ← smul_sub]
    exact ⟨Submodule.smul_mem _ _ h.1,Submodule.smul_mem _ _ h.2⟩

lemma NF_eq {I : Space n} {p q : BoolFn n} (hq : q ∈ remSpace I) (he : p - q ∈ I) :
    NF I p = q := by
  have h := NF_spec I p
  apply normal_unique h.1 hq
  simpa only [sub_sub_sub_cancel_left] using sub_mem he h.2

lemma NF_zero {I : Space n} {p : BoolFn n} (hp : p ∈ I) : NF I p = 0 :=
  NF_eq (zero_mem _) (by simpa using hp)

lemma NF_congr {I : Space n} {p q : BoolFn n} (hpq : p - q ∈ I) : NF I p = NF I q := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact NF_zero hpq

end SemanticD4Core.D4
end
end

