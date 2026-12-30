module

public import SemanticD4.Algebra
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

/-! ## Unsigned incidence and small supports in Proposition 1 -/

abbrev Vars (n : ℕ) := Finset (Fin n)
abbrev Blocks (m : ℕ) := Finset (Fin m)

/-- Duplicate literals are idempotent. A tautology retains all its incident
variables and has zero falsity function. A true sign means a positive literal. -/
structure Clause (n : ℕ) where
  vars : Vars n
  sign : Fin n → Bool
  taut : Bool

abbrev CNF (n m : ℕ) := Fin m → Clause n

variable {m : ℕ} (F : CNF n m)

def WidthLe (ℓ : ℕ) : Prop := ∀ u, (F u).vars.card ≤ ℓ

def neighbors (J : Blocks m) := J.biUnion fun u => (F u).vars

def boundary (J : Blocks m) : Vars n :=
  univ.filter fun i => ∃ u ∈ J, i ∈ (F u).vars ∧ ∀ v ∈ J, i ∈ (F v).vars → v = u

variable {F} {J U : Blocks m} {i : Fin n} {A P : Vars n} {s : ℕ} {c : ℝ}

lemma mem_neigh : i ∈ neighbors F J ↔ ∃ u ∈ J, i ∈ (F u).vars := mem_biUnion

lemma mem_bdry : i ∈ boundary F J ↔
    ∃ u ∈ J, i ∈ (F u).vars ∧ ∀ v ∈ J, i ∈ (F v).vars → v = u := by
  simp [boundary]

lemma boundary_singleton (F : CNF n m) (u : Fin m) : boundary F {u} = (F u).vars := by
  ext; simp [mem_bdry]

lemma neigh_mono (h : J ⊆ U) : neighbors F J ⊆ neighbors F U := by
  intro i hi
  obtain ⟨u,hu,hv⟩ := mem_neigh.mp hi
  exact mem_neigh.mpr ⟨u,h hu,hv⟩

lemma boundary_trace (h : J ⊆ U) (hi : i ∈ boundary F U) (hj : i ∈ neighbors F J) :
    i ∈ boundary F J := by
  obtain ⟨u,hu,hv,unique⟩ := mem_bdry.mp hi
  obtain ⟨v,hh,hi⟩ := mem_neigh.mp hj
  exact mem_bdry.mpr ⟨v,hh,hi,fun w hw hw' =>
    (unique w (h hw) hw').trans (unique v (h hh) hi).symm⟩

lemma boundary_union (F : CNF n m) (J U : Blocks m) :
    boundary F (J ∪ U) ⊆ boundary F J ∪ boundary F U := by
  intro i hi
  obtain ⟨u,hu,hv,_⟩ := mem_bdry.mp hi
  rcases mem_union.mp hu with hj | hk
  · exact mem_union.mpr (.inl (boundary_trace subset_union_left hi (mem_neigh.mpr ⟨u,hj,hv⟩)))
  · exact mem_union.mpr (.inr (boundary_trace subset_union_right hi (mem_neigh.mpr ⟨u,hk,hv⟩)))

/-- A support is the union of all nonempty covered-boundary witnesses. -/
def supp (F : CNF n m) (s : ℕ) (A : Vars n) : Blocks m :=
  (univ.filter fun J : Blocks m => J.Nonempty ∧ J.card ≤ s ∧ boundary F J ⊆ A).biUnion id

lemma mem_supp {u : Fin m} : u ∈ supp F s A ↔
    ∃ J : Blocks m, J.card ≤ s ∧ boundary F J ⊆ A ∧ u ∈ J := by
  constructor
  · intro hu
    obtain ⟨J,hJ,hi⟩ := mem_biUnion.mp hu
    exact ⟨J,(mem_filter.mp hJ).2.2.1,(mem_filter.mp hJ).2.2.2,hi⟩
  · rintro ⟨J,hs,hb,hu⟩
    exact mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨mem_univ _,⟨u,hu⟩,hs,hb⟩,hu⟩

lemma witness_subset (hs : J.card ≤ s) (hb : boundary F J ⊆ A) : J ⊆ supp F s A :=
  fun _ hu => mem_supp.mpr ⟨J,hs,hb,hu⟩

lemma supp_mono (h : P ⊆ A) : supp F s P ⊆ supp F s A := by
  intro u hu
  obtain ⟨J,hs,hb,hj⟩ := mem_supp.mp hu
  exact mem_supp.mpr ⟨J,hs,hb.trans h,hj⟩

/-- Equation (2). -/
structure Expands (F : CNF n m) (s : ℕ) (c : ℝ) : Prop where
  s_pos : 1 ≤ s
  c_pos : 0 < c
  bound : ∀ J : Blocks m, 1 ≤ J.card → J.card ≤ s →
    c * J.card ≤ ((boundary F J).card : ℝ)

def D (c : ℝ) (s : ℕ) : ℕ := ⌊c * s / 2⌋₊

variable (h : Expands F s c)
include h

lemma expansion_all (hs : J.card ≤ s) : c * J.card ≤ ((boundary F J).card : ℝ) := by
  by_cases hj : 1 ≤ J.card
  · exact h.bound J hj hs
  rw [show J.card = 0 by omega, Nat.cast_zero, mul_zero]
  exact Nat.cast_nonneg _

lemma half_size (ha : A.card ≤ D c s) (hs : J.card ≤ s) (hb : boundary F J ⊆ A) :
    2 * J.card ≤ s := by
  have hc := h.c_pos
  have hl : c * (J.card : ℝ) ≤ A.card :=
    (expansion_all h hs).trans (by exact_mod_cast card_le_card hb)
  have hu : (A.card : ℝ) ≤ c * s / 2 :=
    (Nat.cast_le.mpr ha).trans (Nat.floor_le (by positivity))
  have ht : (2:ℝ) * J.card ≤ s := by
    apply le_of_mul_le_mul_left _ hc
    linarith
  exact_mod_cast ht

lemma supp_small_raw (ha : A.card ≤ D c s) :
    2 * (supp F s A).card ≤ s ∧ boundary F (supp F s A) ⊆ A := by
  classical
  suffices aux : ∀ W : Finset (Blocks m), (∀ U ∈ W, U.card ≤ s ∧ boundary F U ⊆ A) →
      2 * (W.biUnion id).card ≤ s ∧ boundary F (W.biUnion id) ⊆ A by
    exact aux _ (fun _ hu => (mem_filter.mp hu).2.2)
  intro W
  induction W using Finset.induction_on with
  | empty => simp [boundary]
  | @insert U W _ ih =>
    intro hw
    obtain ⟨us,ub⟩ := hw U (mem_insert_self _ _)
    have um := half_size h ha us ub
    obtain ⟨ws,wb⟩ := ih (fun J hj => hw J (mem_insert_of_mem hj))
    rw [biUnion_insert, id_eq]
    have sz : (U ∪ W.biUnion id).card ≤ s := (card_union_le _ _).trans (by omega)
    have bd := (boundary_union F U (W.biUnion id)).trans (union_subset ub wb)
    exact ⟨half_size h ha sz bd,bd⟩

theorem small_supports (ha : A.card ≤ D c s) :
    ((supp F s A).card : ℝ) ≤ (A.card : ℝ) / c ∧ (A.card : ℝ) / c ≤ (s : ℝ) / 2 ∧
      boundary F (supp F s A) ⊆ A := by
  obtain ⟨hs,hb⟩ := supp_small_raw h ha
  have hc := h.c_pos
  have hd : (A.card : ℝ) ≤ c * s / 2 :=
    (Nat.cast_le.mpr ha).trans (Nat.floor_le (by positivity))
  refine ⟨(le_div_iff₀ hc).mpr ?_, (div_le_iff₀ hc).mpr (by linarith), hb⟩
  rw [mul_comm]
  exact (expansion_all h (show (supp F s A).card ≤ s by omega)).trans
    (by exact_mod_cast card_le_card hb)

lemma supp_size (ha : A.card ≤ D c s) : (supp F s A).card ≤ s := by
  have := (supp_small_raw h ha).1
  omega

theorem supp_empty : supp F s ∅ = ∅ := by
  obtain ⟨hz,_⟩ := small_supports h (A:=∅) (by simp)
  simpa using hz

theorem support_absorption (ha : A.card ≤ D c s) (hp : P.card ≤ D c s)
    (hs : P ⊆ A ∪ neighbors F (supp F s A)) : supp F s P ⊆ supp F s A := by
  obtain ⟨asize,ab⟩ := supp_small_raw h ha
  obtain ⟨psize,pb⟩ := supp_small_raw h hp
  have hu : (supp F s A ∪ supp F s P).card ≤ s :=
    (card_union_le _ _).trans (by omega)
  have hb : boundary F (supp F s A ∪ supp F s P) ⊆ A := by
    intro i hi
    rcases mem_union.mp (boundary_union _ _ _ hi) with b | b
    · exact ab b
    rcases mem_union.mp (hs (pb b)) with ia | inb
    · exact ia
    exact ab (boundary_trace subset_union_left hi inb)
  exact subset_union_right.trans (witness_subset hu hb)

end SemanticD4Core.D4
end
end

