module

public import SemanticD4.Normal
public import SemanticD4.Supports
public import Mathlib.RingTheory.Ideal.Basic

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

/-! ## Ordinary clauses, their generated ideals and Boolean substitutions -/

variable {m : ℕ} {F : CNF n m} {J U : Blocks m} {A P S : Vars n}

/-- Multilinear polynomials on the variables of A. -/
def onVars (A : Vars n) : Space n :=
  span (ZMod 2) (mon '' {P | P ⊆ A})

lemma mon_on (h : P ⊆ A) : mon P ∈ onVars A := subset_span ⟨P,h,rfl⟩

lemma on_degree (A : Vars n) : onVars A ≤ degLe n A.card :=
  span_mono (Set.image_mono (fun _ h => card_le_card h))

lemma on_mul {f g : BoolFn n} (hf : f ∈ onVars A) (hg : g ∈ onVars A) :
    f*g ∈ onVars A := by
  unfold onVars at hf hg
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨P,hP,rfl⟩ := h
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨Q,hQ,rfl⟩ := h
      rw [mon_mul]
      exact mon_on (union_subset hP hQ)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

def lit (i : Fin n) (b : Bool) : BoolFn n := if b then X i + 1 else X i

/-- Equation f_u = 0 with the positive sign encoded by true. -/
def falsity (C : Clause n) : BoolFn n :=
  if C.taut then 0 else ∏ i ∈ C.vars, lit i (C.sign i)

def axiomsOf (F : CNF n m) : Set (BoolFn n) := Set.range (fun u => falsity (F u))

@[simp] lemma taut_zero (C : Clause n) (h : C.taut = true) : falsity C = 0 := by
  simp [falsity,h]

lemma falsity_on (C : Clause n) : falsity C ∈ onVars C.vars := by
  have one : (1 : BoolFn n) ∈ onVars C.vars := mon_empty ▸
    mon_on (empty_subset C.vars)
  unfold falsity
  split
  · exact zero_mem _
  suffices step : ∀ S ⊆ C.vars, (∏ i ∈ S, lit i (C.sign i)) ∈ onVars C.vars from
    step _ (Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using one
  | @insert i S hi ih =>
    intro sub
    rw [prod_insert hi]
    have x : X i ∈ onVars C.vars := mon_on (singleton_subset_iff.mpr (sub (mem_insert_self _ _)))
    apply on_mul _ (ih (fun _ h => sub (mem_insert_of_mem h)))
    unfold lit
    split
    · exact add_mem x one
    exact x

lemma width_degree {ℓ : ℕ} (hw : WidthLe F ℓ) :
    ∀ p ∈ axiomsOf F, p ∈ degLe n ℓ := by
  rintro _ ⟨u,rfl⟩
  exact deg_mono (hw u) (on_degree _ (falsity_on _))

def clauseIdeal (F : CNF n m) (J : Blocks m) : Ideal (BoolFn n) :=
  Ideal.span ((fun u => falsity (F u)) '' (↑J : Set (Fin m)))

def I (F : CNF n m) (J : Blocks m) : Space n :=
  (clauseIdeal F J).restrictScalars (ZMod 2)

lemma gen_mem {u : Fin m} (hu : u ∈ J) : falsity (F u) ∈ I F J :=
  Ideal.subset_span (s := (fun u => falsity (F u)) '' (↑J : Set (Fin m))) ⟨u,hu,rfl⟩

lemma I_mul {p : BoolFn n} (a : BoolFn n) (hp : p ∈ I F J) : a*p ∈ I F J :=
  (clauseIdeal F J).mul_mem_left a hp

lemma I_mono (h : J ⊆ U) : I F J ≤ I F U := by
  intro x hx
  have sub : clauseIdeal F J ≤ clauseIdeal F U :=
    Ideal.span_mono (Set.image_mono (show (↑J : Set (Fin m)) ⊆ ↑U from h))
  exact sub hx

lemma I_empty (F : CNF n m) : I F ∅ = ⊥ := by
  have h : clauseIdeal F ∅ = ⊥ := by simp [clauseIdeal]
  unfold I
  rw [h]
  rfl

/-- Replace exactly the coordinates in S by the indicated constants. -/
def pin (S : Vars n) (b x : Cube n) : Cube n := fun i => if i ∈ S then b i else x i

def pull (S : Vars n) (b : Cube n) : BoolFn n →ₗ[ZMod 2] BoolFn n where
  toFun p x := p (pin S b x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pull_mul (S : Vars n) (b : Cube n) (p q : BoolFn n) :
    pull S b (p*q) = pull S b p * pull S b q := rfl

lemma pull_mon (S : Vars n) (b : Cube n) (P : Vars n) :
    pull S b (mon P) = 0 ∨ pull S b (mon P) = mon (P \ S) := by
  by_cases hb : ∀ i ∈ P, i ∈ S → b i = true
  · right
    ext x
    have hp : (∀ i ∈ P, pin S b x i = true) ↔ ∀ i ∈ P \ S, x i = true := by
      constructor
      · intro h i hi
        obtain ⟨ha,hs⟩ := mem_sdiff.mp hi
        simpa [pin,hs] using h i ha
      · intro h i hi
        by_cases hs : i ∈ S
        · simpa [pin,hs] using hb i hi hs
        · simpa [pin,hs] using h i (mem_sdiff.mpr ⟨hi,hs⟩)
    change mon P (pin S b x) = mon (P \ S) x
    simp only [mon,hp]
  · left
    ext x
    change mon P (pin S b x) = 0
    apply ite_eq_right
    intro ha
    exact hb (fun i hi hs => by simpa [pin,hs] using ha i hi)

lemma pull_fixed (b : Cube n) (h : Disjoint P S) : pull S b (mon P) = mon P := by
  ext x
  change mon P (pin S b x) = mon P x
  have hp : (∀ i ∈ P, pin S b x i = true) ↔ ∀ i ∈ P, x i = true :=
    forall_congr' fun i => forall_congr' fun hi => by simp [pin, disjoint_left.mp h hi]
  simp only [mon,hp]

lemma pull_on {f : BoolFn n} (hf : f ∈ onVars P) (b : Cube n) (h : Disjoint P S) :
    pull S b f = f := by
  unfold onVars at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A,hA,rfl⟩ := hx
    exact pull_fixed b (Disjoint.mono_left hA h)
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | smul r x _ hx => rw [map_smul,hx]

lemma pull_kill (C : Clause n) {i : Fin n} (hi : i ∈ C.vars) :
    pull {i} C.sign (falsity C) = 0 := by
  ext x
  change falsity C (pin {i} C.sign x) = 0
  unfold falsity
  split
  · rfl
  rw [Finset.prod_apply]
  apply Finset.prod_eq_zero hi
  have hi' : X i (pin {i} C.sign x) = if C.sign i then 1 else 0 := by
    simp [X,mon,pin]
  unfold lit
  split
  · rename_i he
    rw [Pi.add_apply,Pi.one_apply,hi',he]
    decide
  · rename_i he
    simp [hi',he]

lemma pull_ideal (b : Cube n)
    (g : ∀ u ∈ U, pull S b (falsity (F u)) ∈ I F J)
    {p : BoolFn n} (hp : p ∈ I F U) : pull S b p ∈ I F J := by
  change p ∈ span (BoolFn n) ((fun u => falsity (F u)) '' (↑U : Set (Fin m))) at hp
  induction hp using Submodule.span_induction with
  | mem x hx => obtain ⟨u,hu,rfl⟩ := hx; exact g u hu
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => exact I_mul (pull S b r) hx

theorem falsity_zero_iff (C : Clause n) (x : Cube n) :
    falsity C x = 0 ↔ C.taut = true ∨ ∃ i ∈ C.vars, x i = C.sign i := by
  have point (i : Fin n) : lit i (C.sign i) x = 0 ↔ x i = C.sign i := by
    have hv : X i x = if x i then 1 else 0 := by simp [X,mon]
    cases e : C.sign i <;> cases f : x i <;>
      simp only [lit, Pi.add_apply, Pi.one_apply, hv, f, Bool.false_eq_true, ↓reduceIte] <;> decide
  by_cases h : C.taut = true
  · simp [h]
  simp only [falsity,h,Bool.false_eq_true,↓reduceIte,Finset.prod_apply,false_or]
  constructor
  · intro zero
    by_contra none
    exact (Finset.prod_ne_zero_iff.mpr (fun i hi z => none ⟨i,hi,(point i).mp z⟩)) zero
  · rintro ⟨i,hi,hv⟩
    exact Finset.prod_eq_zero hi ((point i).mpr hv)

end SemanticD4Core.D4
end
end

