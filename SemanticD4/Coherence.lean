module

public import SemanticD4.Clauses

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

/-! ## Locality and coherence (Proposition 1, equation (5)) -/

variable {m s : ℕ} {F : CNF n m} {c : ℝ} {J U : Blocks m} {A P T S : Vars n}

def project (S : Vars n) := pull Sᶜ (fun _ => false)

lemma project_mon (S A : Vars n) :
    project S (mon A) = 0 ∨ (A ⊆ S ∧ project S (mon A) = mon A) := by
  by_cases sub : A ⊆ S
  · exact .inr ⟨sub,pull_fixed _ (disjoint_left.mpr fun _ h₁ h₂ => mem_compl.mp h₂ (sub h₁))⟩
  left
  ext x
  change mon A (pin Sᶜ (fun _ => false) x) = 0
  apply ite_eq_right
  intro all
  apply sub
  intro i hi
  by_contra h
  have hj := all i hi
  simp [pin,h] at hj

lemma project_span {f : BoolFn n} {p : Vars n → Prop}
    (hf : f ∈ span (ZMod 2) (mon '' {P | p P})) (S : Vars n) :
    project S f ∈ span (ZMod 2) (mon '' {P | p P ∧ P ⊆ S}) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨P,hP,rfl⟩ := h
    rcases project_mon S P with z | ⟨hs,e⟩
    · rw [z]; exact zero_mem _
    rw [e]
    exact subset_span ⟨P,⟨hP,hs⟩,rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

lemma project_normal (hP : P ⊆ S) (hJ : neighbors F J ⊆ S) :
    project S (NF (I F J) (mon P)) = NF (I F J) (mon P) := by
  let p := NF (I F J) (mon P)
  have hp := NF_spec (I F J) (mon P)
  have rep : project S p ∈ remSpace (I F J) := by
    apply Submodule.span_mono _ (project_span (p:=Standard (I F J)) hp.1 S)
    exact Set.image_mono (fun _ hx => hx.1)
  have he : project S (mon P - p) ∈ I F J := by
    apply pull_ideal _ _ hp.2
    intro u hu
    have hd : Disjoint (F u).vars Sᶜ := disjoint_left.mpr fun i hi hm =>
      mem_compl.mp hm (hJ (mem_neigh.mpr ⟨u,hu,hi⟩))
    rw [pull_on (falsity_on _) _ hd]
    exact gen_mem hu
  have fixed : project S (mon P) = mon P :=
    pull_fixed _ (disjoint_left.mpr fun _ hi hm => mem_compl.mp hm (hP hi))
  rw [map_sub,fixed] at he
  exact (NF_eq rep he).symm

lemma normal_local (hP : P ⊆ S) (hJ : neighbors F J ⊆ S) :
    NF (I F J) (mon P) ∈
      span (ZMod 2) (mon '' {T | T.card ≤ P.card ∧ T ⊆ S}) := by
  rw [← project_normal hP hJ]
  exact project_span (p:=fun T => T.card ≤ P.card) (NF_on_mon (I F J) P).2.1 S

lemma pull_lower {p : BoolFn n} (hp : p ∈ earlierSpan T) (S : Vars n) (b : Cube n) :
    pull S b p ∈ earlierSpan T := by
  unfold earlierSpan at hp
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨A,hA,rfl⟩ := h
    rcases pull_mon S b A with z | e
    · rw [z]; exact zero_mem _
    rw [e]
    exact subset_span ⟨A \ S,lt_of_le_of_lt (ord_sub sdiff_subset) hA,rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

lemma lift_standard (b : Cube n) (hfix : Disjoint T S)
    (mapI : ∀ p ∈ I F U, pull S b p ∈ I F J)
    (std : Standard (I F J) T) : Standard (I F U) T := by
  rintro ⟨p,hp,he⟩
  apply std
  have rel := mapI _ he
  rw [map_sub, pull_fixed b hfix] at rel
  exact ⟨_, pull_lower hp S b, rel⟩

variable (h : Expands F s c)
include h

/-- Peel only U outside the closed set. The incidence graph need not be a forest. -/
theorem coherent_standard (ha : A.card ≤ D c s) (ju : supp F s A ⊆ U) (us : U.card ≤ s)
    (ht : T ⊆ A ∪ neighbors F (supp F s A)) (std : Standard (I F (supp F s A)) T) :
    Standard (I F U) T := by
  classical
  induction U using Finset.strongInductionOn
  · rename_i U ih
    by_cases eq : U = supp F s A
    · rw [eq]; exact std
    have no : ¬boundary F U ⊆ A := fun b =>
      eq (Subset.antisymm (witness_subset us b) ju)
    obtain ⟨i,hi,ia⟩ := not_subset.mp no
    have outside : i ∉ neighbors F (supp F s A) := fun hin =>
      ia ((supp_small_raw h ha).2 (boundary_trace ju hi hin))
    obtain ⟨u,hu,hv,unique⟩ := mem_bdry.mp hi
    have uj : u ∉ supp F s A := fun hm => outside (mem_neigh.mpr ⟨u,hm,hv⟩)
    have sub : supp F s A ⊆ U.erase u := fun v hv' =>
      mem_erase.mpr ⟨fun e => uj (e ▸ hv'),ju hv'⟩
    have fix : Disjoint T {i} := by
      rw [disjoint_singleton_right]
      exact fun hx => (mem_union.mp (ht hx)).elim ia outside
    have small := ih (U.erase u) (erase_ssubset hu) sub
      ((card_le_card (erase_subset _ _)).trans us)
    apply lift_standard (F u).sign fix _ small
    intro p hp
    apply pull_ideal _ _ hp
    intro v hmem
    by_cases he : v = u
    · subst v
      rw [pull_kill _ hv]
      exact zero_mem _
    have hd : Disjoint (F v).vars {i} :=
      disjoint_singleton_right.mpr (fun hw => he (unique v hmem hw))
    rw [pull_on (falsity_on _) _ hd]
    exact gen_mem (mem_erase.mpr ⟨he,hmem⟩)

/-- Equation (5), including an arbitrary subset of the covered variable set. -/
theorem coherence (ha : A.card ≤ D c s) (hp : P ⊆ A)
    (ju : supp F s A ⊆ U) (us : U.card ≤ s) :
    NF (I F U) (mon P) = NF (I F (supp F s A)) (mon P) := by
  have spec := NF_spec (I F (supp F s A)) (mon P)
  apply NF_eq _ (I_mono ju spec.2)
  let S := A ∪ neighbors F (supp F s A)
  have cut := project_normal (hp.trans subset_union_left)
    (show neighbors F (supp F s A) ⊆ S from subset_union_right)
  rw [← cut]
  have hs := project_span (p:=Standard (I F (supp F s A))) spec.1 S
  apply Submodule.span_mono _ hs
  exact Set.image_mono (fun _ ht => coherent_standard h ha ju us ht.2 ht.1)

end SemanticD4Core.D4
end
end

