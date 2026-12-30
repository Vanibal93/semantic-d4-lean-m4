module

public import SemanticD4.Main

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

open scoped Classical

variable {α : ℝ} {n m ℓ j : ℕ}

/-! Non-vacuity checks for the representation of Theorem 1. -/

variable {w : ℕ}

lemma mon_top_product (hw : 1 ≤ w) (A : Vars n) : TopProduct w (mon A) := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,?_⟩
    simp [mon_empty]
  | @insert i A _ ih =>
    obtain ⟨r,g,hg,he⟩ := ih
    refine ⟨r+1,Fin.cons (X i) g,?_,?_⟩
    · intro v
      refine Fin.cases ?_ (fun j => ?_) v
      · simpa only [Fin.cons_zero] using deg_mono hw (Xdeg i)
      · simpa only [Fin.cons_succ] using hg j
    · rw [Fin.prod_univ_succ,← Xmon,he]
      simp only [Fin.cons_zero,Fin.cons_succ]

theorem admits_display (hw : 1 ≤ w) (p : BoolFn n) :
    ∃ l : List (BoolFn n), (∀ T ∈ l, TopProduct w T) ∧ l.sum = p := by
  have h := all_mon p
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨A,rfl⟩ := hy
    exact ⟨[mon A], by simpa using mon_top_product hw A, by simp⟩
  | zero => exact ⟨[], by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨l,hl,rfl⟩ := ha
    obtain ⟨k,hk,rfl⟩ := hb
    exact ⟨l++k, fun t h => (List.mem_append.mp h).elim (hl t) (hk t), List.sum_append⟩
  | smul a p _ hp =>
    rcases bit a with rfl|rfl
    · exact ⟨[],by simp, by simp⟩
    · simpa only [one_smul] using hp

theorem root_accounting_exists {F : Set (BoolFn n)} (π : Refutation n w F) :
    Nonempty (RootAccounting π) := by
  let e := Fintype.equivFin (BoolFn n)
  exact ⟨⟨_,e.symm,fun _ T _ => ⟨e T,e.symm_apply_apply T⟩⟩⟩

/-- After the m input lines, line m+j tests whether any of the first j
clauses is false. Its only parents for j>0 are lines j-1 and m+j-1. -/
theorem unsat_has_refutation (hw : 1 ≤ w) {F : CNF n m} (hu : Unsat F) :
    Nonempty (Refutation n w (axiomsOf F)) := by
  let P (j : ℕ) : BoolFn n := fun x =>
    if ∀ i : Fin m, i.val < j → falsity (F i) x = 0 then 0 else 1
  let L (i : ℕ) := if h : i < m then falsity (F ⟨i,h⟩) else P (i-m)
  have hL (i : ℕ) (hi : i < m) : L i = falsity (F ⟨i,hi⟩) := by simp [L,hi]
  have hP (i : ℕ) : L (m+i) = P i := by simp [L]
  choose terms prod eq using fun i : Fin (m+m+1) => admits_display hw (L i.val)
  refine ⟨⟨m+m, terms, prod,?_,?_⟩⟩
  · intro i
    simp only [eq]
    by_cases h : i.val < m
    · exact .inl ⟨⟨i,h⟩,(hL i h).symm⟩
    right
    by_cases hh : i.val = m
    · left
      ext x
      simp [hh,L,P]
    right
    let j := i.val-m-1
    have hj : j < m := by unfold j; omega
    have hi : i.val = m+(j+1) := by unfold j; omega
    refine ⟨⟨j,by omega⟩,⟨m+j,by omega⟩,Fin.mk_lt_mk.mpr (by omega),Fin.mk_lt_mk.mpr (by omega),?_⟩
    change Entails (L j) (L (m+j)) (L i.val)
    rw [hi,hL j hj,hP,hP]
    intro x hx hy
    have h0 : ∀ v : Fin m, v.val < j → falsity (F v) x = 0 := by simpa [P] using hy
    have h1 : ∀ v : Fin m, v.val < j+1 → falsity (F v) x = 0 := by
      intro v hv
      by_cases h' : v.val = j
      · rw [show v = ⟨j,hj⟩ from Fin.ext h']
        exact hx
      exact h0 v (by omega)
    simp only [P,ite_eq_left h1]
  · rw [eq,Fin.val_last,hP]
    ext x
    have he : ¬∀ i : Fin m, i.val < m → falsity (F i) x = 0 :=
      fun h => hu ⟨x,fun i => h i i.isLt⟩
    simp only [P,ite_eq_right he,Pi.one_apply]

end SemanticD4Core.D4
end
end

