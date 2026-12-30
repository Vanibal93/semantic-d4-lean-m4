module

public import SemanticD4.Coherence
public import SemanticD4.Rank

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

/-! ## Proposition 1. The map on the Boolean ring and its degree restrictions -/

variable {m s K k ℓ : ℕ} {F : CNF n m} {c : ℝ} {A P : Vars n} {U : Blocks m}

/-- One linear extension, restricted below to degrees K and K+1.
No expansion property is asserted for arbitrarily high degrees. -/
def red (F : CNF n m) (s : ℕ) : BoolFn n →ₗ[ZMod 2] BoolFn n :=
  extendMon fun A => NF (I F (supp F s A)) (mon A)

lemma red_mon (F : CNF n m) (s : ℕ) (A : Vars n) :
    red F s (mon A) = NF (I F (supp F s A)) (mon A) := extendMon_apply _ _

theorem degree_preserved (F : CNF n m) (s k : ℕ) (p : BoolFn n) (hp : p ∈ degLe n k) :
    red F s p ∈ degLe n k := by
  unfold degLe at hp
  induction hp using Submodule.span_induction with
  | mem x h =>
    obtain ⟨A,ha,rfl⟩ := h
    rw [red_mon]
    exact deg_mono ha (NF_on_mon _ _).2.1
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- Equation (3), with the stated domain and codomain. -/
def reduction (F : CNF n m) (s K : ℕ) : degLe n K →ₗ[ZMod 2] degLe n K :=
  (red F s).restrict (degree_preserved F s K)

lemma red_zeros {p : BoolFn n} (hp : p ∈ degLe n K) :
    p ∈ zeros (reduction F s K) ↔ red F s p = 0 := by
  rw [zeros_iff _ hp]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

variable (h : Expands F s c)
include h

lemma red_coherent (hp : P.card ≤ D c s) (sub : supp F s P ⊆ U) (us : U.card ≤ s) :
    red F s (mon P) = NF (I F U) (mon P) := by
  rw [red_mon]
  exact (coherence h hp (Subset.refl _) sub us).symm

lemma common_normal_form (ha : A.card ≤ D c s) {p : BoolFn n} (hp : p ∈ onVars A) :
    red F s p = NF (I F (supp F s A)) p := by
  unfold onVars at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P,hs,rfl⟩ := hx
    exact red_coherent h ((card_le_card hs).trans ha) (supp_mono hs) (supp_size h ha)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul r x _ hx => rw [map_smul,map_smul,hx]

/-- Equation (6). All divisors use one ideal even for mixed signs. -/
theorem axiom_annihilation (u : Fin m) (hu : (F u).vars.card ≤ D c s) :
    red F s (falsity (F u)) = 0 := by
  rw [common_normal_form h hu (falsity_on _)]
  apply NF_zero
  apply gen_mem
  have sz : ({u} : Blocks m).card ≤ s := by simpa using h.s_pos
  exact witness_subset sz (boundary_singleton F u).subset (mem_singleton_self u)

/-- Multilinearisation gives X_i X_P = X_{insert i P}, even for i in P.
Absorption places every resulting support in the same larger ideal. -/
lemma lifted_term (i : Fin n) (ha : A.card + 1 ≤ D c s)
    (hp : P.card ≤ A.card) (sub : P ⊆ A ∪ neighbors F (supp F s A)) :
    red F s (X i * mon P) = NF (I F (supp F s (insert i A))) (X i * mon P) := by
  rw [Xmon]
  have da := (card_insert_le i A).trans ha
  have dp := (card_insert_le i P).trans ((Nat.succ_le_succ hp).trans ha)
  apply red_coherent h dp _ (supp_size h da)
  apply support_absorption h da dp
  intro j hj
  rcases mem_insert.mp hj with e | hj
  · exact mem_union.mpr (.inl (mem_insert.mpr (.inl e)))
  rcases mem_union.mp (sub hj) with hm | hm
  · exact mem_union.mpr (.inl (mem_insert_of_mem hm))
  exact mem_union.mpr (.inr (neigh_mono (supp_mono (subset_insert _ _)) hm))

lemma lift_mon (i : Fin n) (ha : A.card + 1 ≤ D c s) :
    red F s (X i * red F s (mon A)) = red F s (X i * mon A) := by
  let J := supp F s A
  let U := supp F s (insert i A)
  have sub : J ⊆ U := supp_mono (subset_insert _ _)
  have loc : red F s (mon A) ∈
      span (ZMod 2) (mon '' {P | P.card ≤ A.card ∧ P ⊆ A ∪ neighbors F J}) := by
    rw [red_mon]
    exact normal_local subset_union_left subset_union_right
  have aux (p : BoolFn n)
      (hp : p ∈ span (ZMod 2) (mon '' {P | P.card ≤ A.card ∧ P ⊆ A ∪ neighbors F J})) :
      red F s (X i * p) = NF (I F U) (X i * p) := by
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨P,hp,rfl⟩ := hx
      exact lifted_term h i ha hp.1 hp.2
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add,map_add,map_add,hx,hy]
    | smul r x _ hx => rw [mul_smul_comm,map_smul,map_smul,hx]
  rw [aux _ loc]
  have diff : mon A - red F s (mon A) ∈ I F U := by
    rw [red_mon]
    exact I_mono sub (NF_spec _ _).2
  have mul := I_mul (X i) diff
  rw [mul_sub] at mul
  rw [← NF_congr mul]
  rw [Xmon,red_mon]

/-- Equation (7), extended linearly before using the final degree bound. -/
theorem multiplication_lift (hK : K + 1 ≤ D c s) (i : Fin n)
    {p : BoolFn n} (hp : p ∈ degLe n K) :
    red F s (X i * red F s p) = red F s (X i * p) := by
  unfold degLe at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A,hA,rfl⟩ := hx
    exact lift_mon h i ((Nat.succ_le_succ hA).trans hK)
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,mul_add,hx,hy]
  | smul r x _ hx => simp only [map_smul,mul_smul_comm,hx]

theorem multiplication_closure (hK : K + 1 ≤ D c s) (i : Fin n)
    {p : BoolFn n} (hp : p ∈ zeros (reduction F s K))
    (dp : X i * p ∈ degLe n K) : X i * p ∈ zeros (reduction F s K) := by
  have d : p ∈ degLe n K := by
    obtain ⟨x,_,rfl⟩ := Submodule.mem_map.mp hp
    exact x.property
  apply (red_zeros dp).mpr
  rw [← multiplication_lift h hK i d, (red_zeros d).mp hp,mul_zero,map_zero]

/-- Proposition 1. The sharp hypothesis is width at most K for all clauses. -/
theorem ordinary_cnf_pseudo_reduction (hK : K + 1 ≤ D c s) (hw : WidthLe F K) :
    IsPseudoReduction n K (axiomsOf F) (reduction F s K) := by
  constructor
  · rintro _ ⟨u,rfl⟩
    apply (red_zeros (deg_mono (hw u) (on_degree _ (falsity_on _)))).mpr
    exact axiom_annihilation h u ((hw u).trans (by omega))
  · intro p i hp dp
    exact multiplication_closure h hK i hp dp

omit h

/-- Empty support means the relevant ideal is zero, with no degree premise. -/
theorem empty_support_fixed (he : supp F s A = ∅) : red F s (mon A) = mon A := by
  rw [red_mon,he]
  have t := (NF_spec (I F ∅) (mon A)).2
  rw [I_empty, Submodule.mem_bot, sub_eq_zero] at t
  rw [I_empty]
  exact t.symm

def safeLevel (F : CNF n m) (s k : ℕ) : Finset (Vars n) :=
  univ.filter fun A => A.card = k ∧ supp F s A = ∅

lemma level_spec (A : ↥(safeLevel F s k)) :
    A.val.card = k ∧ supp F s A.val = ∅ := (mem_filter.mp A.property).2

/-- Independence is simultaneous, including when k = 0 or the level is empty. -/
theorem empty_support_independent (F : CNF n m) (s k : ℕ) :
    LinearIndependent (ZMod 2) (fun A : ↥(safeLevel F s k) => red F s (mon A.val)) := by
  have he : (fun A : ↥(safeLevel F s k) => red F s (mon A.val)) =
      (@mon n) ∘ (fun A : ↥(safeLevel F s k) => A.val) :=
    funext fun A => empty_support_fixed (level_spec A).2
  rw [he]
  exact (mon_independent n).comp _ Subtype.val_injective

/-- Equation (4) in the manuscript. -/
theorem empty_support_rank (F : CNF n m) (s : ℕ) (hk : k ≤ K) :
    (safeLevel F s k).card ≤ finrank (ZMod 2) (restrictR (reduction F s K) hk).range := by
  let L := restrictR (reduction F s K) hk
  let v (A : ↥(safeLevel F s k)) : L.range :=
    L.rangeRestrict ⟨mon A.val, mon_mem (level_spec A).1.le⟩
  let inc := (degLe n K).subtype.comp L.range.subtype
  have hv : LinearIndependent (ZMod 2) v :=
    LinearIndependent.of_comp inc (empty_support_independent F s k)
  simpa only [Fintype.card_coe] using hv.fintype_card_le_finrank

/-- Propositions 1 and 2 together, conditional only on the explicit deterministic
width, expansion and integer budgets. No random formula estimate is assumed. -/
theorem cnf_size_from_safe (h : Expands F s c) (hwid : WidthLe F ℓ)
    {w : ℕ} (π : Refutation n w (axiomsOf F)) (hw : 1 ≤ w) (hwk : 2*w ≤ k) (r : ℕ)
    (budget : 3*(k + max ℓ (r*w)) ≤ n)
    (slack : 3*(k + max ℓ (r*w)) + 1 ≤ D c s) :
    (2:ℝ) * topCount π * n.choose k * Real.exp (-(r / 4 : ℝ) * ((k:ℝ)/(2*n))^w) ≥
      ((safeLevel F s k).card : ℝ) := by
  let B := 3*(k+max ℓ (r*w))
  have wid : WidthLe F B := fun u => (hwid u).trans (by unfold B; omega)
  have pseudo := ordinary_cnf_pseudo_reduction h slack wid
  have est := size_from_rank π (width_degree hwid) hw hwk r budget (reduction F s B) pseudo
  have low := empty_support_rank F s (show k ≤ B by unfold B; omega)
  exact le_trans (Nat.cast_le.mpr low) est

end SemanticD4Core.D4
end
end

