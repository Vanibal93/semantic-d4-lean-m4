module

public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Two rank estimates for Boolean functions

The singleton-part case over the field of two elements. The proof uses a
graded colexicographic pivot order and the local LYM inequality. It uses
the evaluation matrix only through finite-dimensional linear maps.
-/

@[expose] public section

noncomputable section

open Finset Module Submodule
open scoped FinsetFamily
open Finset.Colex

namespace SemanticD4Core

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev BoolFn (n : ℕ) := Cube n → ZMod 2

variable {n : ℕ}

/-- The squarefree monomial with support s. -/
def mon (s : Finset (Fin n)) : BoolFn n :=
  fun x => if ∀ i ∈ s, x i = true then 1 else 0

/-- The subspace of functions of multilinear degree at most k. -/
def degLe (n k : ℕ) : Submodule (ZMod 2) (BoolFn n) :=
  span (ZMod 2) (mon '' {s : Finset (Fin n) | s.card ≤ k})

def mulSubspace (a : BoolFn n) (V : Submodule (ZMod 2) (BoolFn n)) :=
  V.map (LinearMap.mulLeft (ZMod 2) a)

/-- The cumulative binomial count, with the usual convention above n. -/
def H (n k : ℕ) : ℕ := ∑ i ∈ range (k + 1), n.choose i

private lemma bit (x : ZMod 2) : x = 0 ∨ x = 1 := by
  exact (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x

private lemma mon_mul (s t : Finset (Fin n)) : mon s * mon t = mon (s ∪ t) := by
  ext x
  simp only [Pi.mul_apply, mon, mem_union]
  have h : (∀ i, i ∈ s ∨ i ∈ t → x i = true) ↔
      (∀ i ∈ s, x i = true) ∧ (∀ i ∈ t, x i = true) := by
    constructor
    · intro h
      exact ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩
    · rintro ⟨hs, ht⟩ i (hi | hi)
      · exact hs i hi
      · exact ht i hi
  simp only [h]
  split_ifs <;> simp_all

private lemma mon_mem {s : Finset (Fin n)} {k : ℕ} (h : s.card ≤ k) :
    mon s ∈ degLe n k := subset_span ⟨s, h, rfl⟩

private lemma one_deg (n k : ℕ) : (1 : BoolFn n) ∈ degLe n k := by
  have he : mon (∅ : Finset (Fin n)) = 1 := by ext; simp [mon]
  rw [← he]
  exact mon_mem (by simp)

private lemma mul_deg {i j : ℕ} {f g : BoolFn n}
    (hf : f ∈ degLe n i) (hg : g ∈ degLe n j) : f * g ∈ degLe n (i + j) := by
  unfold degLe at hf hg
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨s, hs, rfl⟩ := h
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨t, ht, rfl⟩ := h
      rw [mon_mul]
      exact mon_mem ((card_union_le s t).trans (Nat.add_le_add hs ht))
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-! ## Graded pivots -/

private def key (s : Finset (Fin n)) := toLex (s.card, toColex s)

private lemma key_inj : Function.Injective (@key n) := by
  intro s t e
  exact toColex.injective (congrArg (fun p => (ofLex p).2) e)

private lemma key_degree {t s : Finset (Fin n)} (h : key t < key s) :
    t.card ≤ s.card := by
  rcases Prod.Lex.lt_iff.mp h with h | h
  · exact le_of_lt h
  · exact le_of_eq h.1

private lemma key_insert {s t : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ s) (h : key t < key s) :
    key (insert i t) < key (insert i s) := by
  apply Prod.Lex.lt_iff.mpr
  change (insert i t).card < (insert i s).card ∨
    (insert i t).card = (insert i s).card ∧ toColex (insert i t) < toColex (insert i s)
  rw [card_insert_of_notMem hi]
  by_cases hit : i ∈ t
  · left
    rw [insert_eq_of_mem hit]
    exact Nat.lt_succ_of_le (key_degree h)
  rw [card_insert_of_notMem hit]
  rcases Prod.Lex.lt_iff.mp h with hlt | ⟨he, hc⟩
  · exact Or.inl (Nat.succ_lt_succ hlt)
  right
  refine ⟨congrArg Nat.succ he, ?_⟩
  apply (toColex_sdiff_lt_toColex_sdiff
    (singleton_subset_iff.mpr (mem_insert_self i t))
    (singleton_subset_iff.mpr (mem_insert_self i s))).mp
  simpa only [sdiff_singleton_eq_erase, erase_insert hit, erase_insert hi] using
    (show toColex t < toColex s from hc)

private def col (a : BoolFn n) (s : Finset (Fin n)) := a * mon s

private def earlier (a : BoolFn n) (s : Finset (Fin n)) :=
  span (ZMod 2) (col a '' {t | key t < key s})

private def pivot (a : BoolFn n) (s : Finset (Fin n)) : Prop :=
  col a s ∉ earlier a s

private lemma col_insert (a : BoolFn n) (s : Finset (Fin n)) (i : Fin n) :
    col a s * mon {i} = col a (insert i s) := by
  simp [col, mul_assoc, mon_mul, union_comm s]

/-- Multiplying a dependence by one new variable keeps all earlier terms earlier. -/
private lemma pivot_erase {a : BoolFn n} {s : Finset (Fin n)} {i : Fin n}
    (hs : pivot a s) (hi : i ∈ s) : pivot a (s.erase i) := by
  intro he
  have hm : ∀ y ∈ earlier a (s.erase i), y * mon {i} ∈ earlier a s := by
    intro y hy
    unfold earlier at hy
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨t, ht, rfl⟩ := h
      rw [col_insert]
      have ht' := key_insert (notMem_erase i s) ht
      rw [insert_erase hi] at ht'
      exact subset_span ⟨insert i t, ht', rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  apply hs
  simpa only [col_insert, insert_erase hi] using hm _ he

open scoped Classical in
private def pivots (a : BoolFn n) (k : ℕ) :=
  univ.filter (fun s : Finset (Fin n) => s.card ≤ k ∧ pivot a s)

private lemma mem_pivots {a : BoolFn n} {k : ℕ} {s : Finset (Fin n)} :
    s ∈ pivots a k ↔ s.card ≤ k ∧ pivot a s := by
  classical
  simp [pivots]

private def basisCol (a : BoolFn n) (k : ℕ) (s : ↥(pivots a k)) := col a s.val

private lemma pivot_li (a : BoolFn n) (k : ℕ) :
    LinearIndependent (ZMod 2) (basisCol a k) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f h i
  by_contra hi
  let p := univ.filter fun j : ↥(pivots a k) => f j ≠ 0
  have hp : p.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hmax⟩ := p.exists_max_image (fun j => key j.val) hp
  have fj := (bit (f j)).resolve_left (mem_filter.mp hj).2
  have hm : ∑ t ∈ univ.erase j, f t • basisCol a k t ∈ earlier a j.val := by
    apply Submodule.sum_mem
    intro t ht
    by_cases hft : f t = 0
    · simp [hft]
    apply Submodule.smul_mem
    have lt : key t.val < key j.val :=
      lt_of_le_of_ne (hmax t (mem_filter.mpr ⟨mem_univ _, hft⟩))
        (fun e => (mem_erase.mp ht).1 (Subtype.ext (key_inj e)))
    exact subset_span ⟨t.val, lt, rfl⟩
  rw [sum_erase_eq_sub (mem_univ j), h, fj, one_smul, zero_sub, neg_mem_iff] at hm
  exact (mem_pivots.mp j.property).2 hm

private lemma pivot_span (a : BoolFn n) (k : ℕ) :
    mulSubspace a (degLe n k) = span (ZMod 2) (Set.range (basisCol a k)) := by
  classical
  unfold mulSubspace degLe
  rw [Submodule.map_span, Set.image_image]
  change span (ZMod 2) (col a '' {s | s.card ≤ k}) = _
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    change s.card ≤ k at hs
    change col a s ∈ span (ZMod 2) (Set.range (basisCol a k))
    have wf : WellFounded (fun s t : Finset (Fin n) => key s < key t) := by
      let : IsTrans _ (fun s t : Finset (Fin n) => key s < key t) :=
        ⟨fun _ _ _ h₁ h₂ => lt_trans h₁ h₂⟩
      let : Std.Irrefl (fun s t : Finset (Fin n) => key s < key t) :=
        ⟨fun _ => lt_irrefl _⟩
      exact Finite.wellFounded_of_trans_of_irrefl _
    induction s using wf.induction with
    | h s ih =>
      by_cases h : pivot a s
      · exact subset_span ⟨⟨s, mem_pivots.mpr ⟨hs, h⟩⟩, rfl⟩
      have hle : earlier a s ≤ span (ZMod 2) (Set.range (basisCol a k)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨t, ht, rfl⟩
        exact ih t ht ((key_degree ht).trans hs)
      exact hle (not_not.mp h)
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    exact subset_span ⟨s.val, (mem_pivots.mp s.property).1, rfl⟩

private lemma rank_pivots (a : BoolFn n) (k : ℕ) :
    finrank (ZMod 2) (mulSubspace a (degLe n k)) = (pivots a k).card := by
  rw [pivot_span, finrank_span_eq_card (pivot_li a k), Fintype.card_coe]

/-! ## Lemma 4.11 for a single block -/

open scoped Classical in
private def layer (a : BoolFn n) (i : ℕ) :=
  univ.filter fun s : Finset (Fin n) => s.card = i ∧ pivot a s

private lemma mem_layer {a : BoolFn n} {i : ℕ} {s : Finset (Fin n)} :
    s ∈ layer a i ↔ s.card = i ∧ pivot a s := by
  classical
  simp [layer]

private lemma rank_sum (a : BoolFn n) (k : ℕ) :
    finrank (ZMod 2) (mulSubspace a (degLe n k)) =
      ∑ i ∈ range (k + 1), (layer a i).card := by
  rw [rank_pivots]
  have ht : ∀ s ∈ pivots a k, s.card ∈ range (k + 1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_pivots.mp h).1)
  have eq := sum_fiberwise_of_maps_to (g := Finset.card) ht (fun _ => 1 : Finset (Fin n) → ℕ)
  simp only [sum_const, smul_eq_mul, mul_one] at eq
  rw [← eq]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
  congr 1
  ext s
  simp only [mem_filter, mem_pivots, mem_layer]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le.trans hi', h.2⟩, h.1⟩⟩

private lemma rank_le_H (a : BoolFn n) (k : ℕ) :
    finrank (ZMod 2) (mulSubspace a (degLe n k)) ≤ H n k := by
  rw [rank_sum, H]
  refine sum_le_sum fun i _ => ?_
  have sub : layer a i ⊆ powersetCard i (univ : Finset (Fin n)) :=
    fun s hs => mem_powersetCard.mpr ⟨subset_univ s, (mem_layer.mp hs).1⟩
  simpa only [card_powersetCard, card_univ, Fintype.card_fin] using card_le_card sub

private lemma H_pos (n k : ℕ) : 0 < H n k := by
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩

private lemma H_mono {j k : ℕ} (n : ℕ) (h : j ≤ k) : H n j ≤ H n k :=
  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) (fun _ _ _ => Nat.zero_le _)

private lemma layer_antitone (a : BoolFn n) :
    Antitone (fun i => ((layer a i).card : ℚ) / n.choose i) := by
  apply antitone_nat_of_succ_le
  intro i
  have hs : (↑(layer a (i + 1)) : Set (Finset (Fin n))).Sized (i + 1) :=
    fun _ h => (mem_layer.mp h).1
  have hsub : ∂ (layer a (i + 1)) ⊆ layer a i := by
    intro s h
    obtain ⟨t, ht, v, hv, rfl⟩ := mem_shadow_iff.mp h
    obtain ⟨hsize, hp⟩ := mem_layer.mp ht
    exact mem_layer.mpr ⟨by rw [card_erase_of_mem hv, hsize, Nat.add_sub_cancel],
      pivot_erase hp hv⟩
  have h := local_lubell_yamamoto_meshalkin_inequality_div (𝕜 := ℚ) (Nat.succ_ne_zero i) hs
  rw [Fintype.card_fin, Nat.succ_sub_one] at h
  exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub)
    (Nat.cast_nonneg _))

private lemma ratio_step (a : BoolFn n) (k : ℕ) (hkn : k + 1 ≤ n) :
    (finrank (ZMod 2) (mulSubspace a (degLe n (k+1))) : ℚ) / H n (k+1) ≤
    (finrank (ZMod 2) (mulSubspace a (degLe n k)) : ℚ) / H n k := by
  have cross : (layer a (k+1)).card * H n k ≤
      (∑ i ∈ range (k + 1), (layer a i).card) * n.choose (k + 1) := by
    unfold H
    rw [Finset.mul_sum, Finset.sum_mul]
    apply sum_le_sum
    intro i hi
    have hik : i ≤ k + 1 := (mem_range.mp hi).le
    have h := layer_antitone a hik
    have d₁ : (0 : ℚ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hkn
    have d₂ : (0 : ℚ) < n.choose i := by exact_mod_cast Nat.choose_pos (hik.trans hkn)
    exact_mod_cast (div_le_div_iff₀ d₁ d₂).mp h
  rw [div_le_div_iff₀ (by exact_mod_cast H_pos n (k+1)) (by exact_mod_cast H_pos n k)]
  norm_cast
  rw [rank_sum, rank_sum, sum_range_succ]
  have recH : H n (k+1) = H n k + n.choose (k+1) := sum_range_succ _ _
  rw [recH, add_mul, mul_add]
  exact Nat.add_le_add_left cross _

/-- The multiplier a is unrestricted. Only the test spaces are degree bounded. -/
theorem hilbert_ratio_mono (a : BoolFn n) {j k : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) :
    (finrank (ZMod 2) (mulSubspace a (degLe n j)) : ℚ) / H n j ≥
    (finrank (ZMod 2) (mulSubspace a (degLe n k)) : ℚ) / H n k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ratio_step a k hkn).trans (ih (Nat.le_of_succ_le hkn))

/-! ## Pivot columns and averaging -/

/-- A minimum set of separating columns has a vector isolating each column.
The construction also works for the zero space, with the empty set of columns. -/
private lemma columns (U : Submodule (ZMod 2) (BoolFn n)) :
    ∃ C : Finset (Cube n), finrank (ZMod 2) U ≤ C.card ∧
      ∀ x ∈ C, ∃ f ∈ U, f x = 1 ∧ ∀ y ∈ C, y ≠ x → f y = 0 := by
  classical
  let good (C : Finset (Cube n)) := ∀ f ∈ U, (∀ x ∈ C, f x = 0) → f = 0
  let sets := univ.filter good
  have h0 : sets.Nonempty := by
    refine ⟨univ, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro f _ hf
    exact funext fun x => hf x (mem_univ _)
  obtain ⟨C, hC, least⟩ := sets.exists_min_image Finset.card h0
  have gc : good C := (mem_filter.mp hC).2
  refine ⟨C, ?_, ?_⟩
  · let ev : U →ₗ[ZMod 2] (↥C → ZMod 2) :=
      { toFun := fun f x => f.val x.val
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have inj : Function.Injective ev := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro f hf
      apply Subtype.ext
      exact gc f.val f.property (fun x hx => congrFun hf ⟨x, hx⟩)
    simpa only [Module.finrank_pi, Fintype.card_coe] using
      (LinearMap.finrank_le_finrank_of_injective inj)
  · intro x hx
    have bad : ¬good (C.erase x) := fun h =>
      (card_lt_card (erase_ssubset hx)).not_ge
        (least _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    unfold good at bad
    push Not at bad
    obtain ⟨f, hf, hz, hn⟩ := bad
    have nz : f x ≠ 0 := by
      intro h
      apply hn
      apply gc _ hf
      intro y hy
      by_cases he : y = x
      · exact he ▸ h
      exact hz y (mem_erase.mpr ⟨he, hy⟩)
    exact ⟨f, hf, (bit _).resolve_left nz, fun y hy he => hz y (mem_erase.mpr ⟨he, hy⟩)⟩

private lemma balanced (Q : Submodule (ZMod 2) (BoolFn n)) (x : Cube n)
    (hx : ∃ q ∈ Q, q x = 1) [Fintype Q] :
    2 * (∑ q : Q, if q.val x = 1 then 1 else 0 : ℕ) = Fintype.card Q := by
  classical
  obtain ⟨z, hz, hz1⟩ := hx
  let perm := Equiv.addRight (⟨z, hz⟩ : Q)
  let vote (q : Q) : ℕ := if q.val x = 1 then 1 else 0
  have split (q : Q) : vote q + vote (perm q) = 1 := by
    have he : (perm q).val x = q.val x + 1 := by
      change q.val x + z x = _
      rw [hz1]
    unfold vote
    rw [he]
    rcases bit (q.val x) with h | h <;> rw [h] <;> decide
  have e : (∑ q : Q, vote (perm q)) = ∑ q : Q, vote q :=
    Fintype.sum_equiv perm _ _ (fun _ => rfl)
  change 2 * (∑ q : Q, vote q) = _
  calc
    _ = (∑ q : Q, vote q) + ∑ q : Q, vote (perm q) := by rw [e, two_mul]
    _ = ∑ q : Q, (vote q + vote (perm q)) := (Finset.sum_add_distrib).symm
    _ = _ := by simp [split]

/-- Summing the exact per-column symmetry yields a single simultaneous choice. -/
private lemma cover_half (Q : Submodule (ZMod 2) (BoolFn n)) (C : Finset (Cube n))
    (h : ∀ x ∈ C, ∃ q ∈ Q, q x = 1) :
    ∃ q ∈ Q, C.card ≤ 2 * (C.filter fun x => q x = 1).card := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let count (q : Q) := (C.filter fun x => q.val x = 1).card
  have he : (∑ _ : Q, C.card) = ∑ q : Q, 2 * count q := by
    unfold count
    simp only [card_filter]
    rw [← Finset.mul_sum, Finset.sum_comm (s := (univ : Finset Q)) (t := C),
      Finset.mul_sum]
    rw [Finset.sum_congr (s₁ := C) (g := fun _ => Fintype.card Q)
      rfl (fun x hx => balanced Q x (h x hx))]
    simp [mul_comm]
  obtain ⟨q, _, hq⟩ := Finset.exists_le_of_sum_le univ_nonempty he.le
  exact ⟨q.val, q.property, hq⟩

private lemma isolated_rank (V : Submodule (ZMod 2) (BoolFn n)) (C : Finset (Cube n))
    (h : ∀ x ∈ C, ∃ f ∈ V, f x = 1 ∧ ∀ y ∈ C, y ≠ x → f y = 0) :
    C.card ≤ finrank (ZMod 2) V := by
  classical
  have ex (x : ↥C) : ∃ v : V, v.val x.val = 1 ∧
      ∀ y : ↥C, y ≠ x → v.val y.val = 0 := by
    obtain ⟨v, hv, h1, h0⟩ := h x.val x.property
    exact ⟨⟨v, hv⟩, h1, fun y hy => h0 y.val y.property (fun e => hy (Subtype.ext e))⟩
  choose v h1 h0 using ex
  have li : LinearIndependent (ZMod 2) v := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf x
    have he := congrArg (fun u : V => u.val x.val) hf
    change ((↑(∑ j, f j • v j) : BoolFn n) x.val) = 0 at he
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single x] at he
    · simpa only [Submodule.coe_smul_of_tower, Pi.smul_apply, h1, smul_eq_mul, mul_one] using he
    · intro j _ hj
      change f j * (v j).val x.val = 0
      rw [h0 j x (Ne.symm hj), mul_zero]
    · simp
  simpa only [Fintype.card_coe] using li.fintype_card_le_finrank

private lemma half_rank (U Q : Submodule (ZMod 2) (BoolFn n))
    (h : ∀ x : Cube n, (∃ f ∈ U, f x = 1) → ∃ q ∈ Q, q x = 1) :
    ∃ q ∈ Q, finrank (ZMod 2) U ≤ 2 * finrank (ZMod 2) (mulSubspace q U) := by
  classical
  obtain ⟨C, hr, sep⟩ := columns U
  have active : ∀ x ∈ C, ∃ q ∈ Q, q x = 1 := by
    intro x hx
    obtain ⟨f, hf, hfx, _⟩ := sep x hx
    exact h x ⟨f, hf, hfx⟩
  obtain ⟨q, hq, cnt⟩ := cover_half Q C active
  refine ⟨q, hq, hr.trans (cnt.trans (Nat.mul_le_mul_left _ ?_))⟩
  apply isolated_rank
  intro x hx
  obtain ⟨hcx, hqx⟩ := mem_filter.mp hx
  obtain ⟨f, hf, hfx, hfy⟩ := sep x hcx
  refine ⟨q * f, Submodule.mem_map.mpr ⟨f, hf, rfl⟩, ?_, ?_⟩
  · rw [Pi.mul_apply, hfx, hqx, one_mul]
  · intro y hy hne
    rw [Pi.mul_apply, hfy y (mem_filter.mp hy).1 hne, mul_zero]

/-! ## One application of rank-nullity -/

private lemma mul_mem_iff {a f : BoolFn n} {V : Submodule (ZMod 2) (BoolFn n)} :
    f ∈ mulSubspace a V ↔ ∃ u ∈ V, a * u = f := Submodule.mem_map

private lemma mul_comp (a b : BoolFn n) (V : Submodule (ZMod 2) (BoolFn n)) :
    mulSubspace a (mulSubspace b V) = mulSubspace (a*b) V := by
  ext f
  simp only [mul_mem_iff]
  constructor
  · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, mul_assoc _ _ _⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨b * v, ⟨v, hv, rfl⟩, (mul_assoc _ _ _).symm⟩

private lemma ann (q : BoolFn n) : (1 + q) * q = 0 := by
  ext x
  simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.zero_apply]
  rcases bit (q x) with h | h <;> rw [h] <;> decide

private lemma rank_null (V W : Submodule (ZMod 2) (BoolFn n)) (u : BoolFn n)
    (sub : W ≤ V) (kill : ∀ y ∈ W, u * y = 0) :
    finrank (ZMod 2) (mulSubspace u V) + finrank (ZMod 2) W ≤ finrank (ZMod 2) V := by
  let L := (LinearMap.mulLeft (ZMod 2) u).domRestrict V
  let incl : W →ₗ[ZMod 2] L.ker :=
    { toFun := fun y => ⟨⟨y.val, sub y.property⟩, LinearMap.mem_ker.mpr (kill _ y.property)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective incl := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : L.ker => z.val.val) h)
  have h := L.finrank_range_add_finrank_ker
  have hr : L.range = mulSubspace u V := LinearMap.range_domRestrict _ _
  rw [hr] at h
  exact (Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective inj) _).trans h.le

private lemma lose_rank {k w : ℕ} (hwk : w ≤ k) (b q : BoolFn n)
    (hq : q ∈ degLe n w) :
    finrank (ZMod 2) (mulSubspace ((1 + q) * b) (degLe n k)) +
      finrank (ZMod 2) (mulSubspace q (mulSubspace b (degLe n (k - w)))) ≤
      finrank (ZMod 2) (mulSubspace b (degLe n k)) := by
  rw [← mul_comp]
  apply rank_null
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := mul_mem_iff.mp hy
    obtain ⟨v, hv, rfl⟩ := mul_mem_iff.mp hu
    apply mul_mem_iff.mpr
    refine ⟨q * v, ?_, mul_left_comm _ _ _⟩
    simpa only [Nat.add_sub_of_le hwk] using mul_deg hq hv
  · intro y hy
    obtain ⟨v, _, rfl⟩ := mul_mem_iff.mp hy
    rw [← mul_assoc, ann, zero_mul]

/-- Rank-nullity and the Hilbert ratio supply the exact real contraction. -/
private lemma numeric_step {r s d t A B : ℕ} (pos : 0 < B)
    (hr : (r : ℚ) / B ≤ (s : ℚ) / A) (pa : 0 < A)
    (hd : s ≤ 2*d) (ht : t + d ≤ r) :
    (t : ℝ) ≤ (r : ℝ) * (1 - (A : ℝ) / (2 * B)) := by
  have hnat : r * A ≤ s * B := by
    exact_mod_cast (div_le_div_iff₀ (by exact_mod_cast pos : (0 : ℚ) < B)
      (by exact_mod_cast pa : (0 : ℚ) < A)).mp hr
  have aux : 2*B*t + r*A ≤ 2*B*r := by
    calc
      _ ≤ 2*B*t + 2*d*B := Nat.add_le_add_left
        (hnat.trans (Nat.mul_le_mul_right _ hd)) _
      _ = 2*B*(t+d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have hB : (0 : ℝ) < B := by exact_mod_cast pos
  have aux' : (2:ℝ)*B*t + r*A ≤ 2*B*r := by exact_mod_cast aux
  field_simp
  linarith

private lemma contract {k w : ℕ} (hwk : w ≤ k) (hkn : k ≤ n) (b q : BoolFn n)
    (hq : q ∈ degLe n w)
    (half : finrank (ZMod 2) (mulSubspace b (degLe n (k-w))) ≤
      2 * finrank (ZMod 2) (mulSubspace q (mulSubspace b (degLe n (k-w))))) :
    (finrank (ZMod 2) (mulSubspace ((1+q)*b) (degLe n k)) : ℝ) ≤
      (finrank (ZMod 2) (mulSubspace b (degLe n k)) : ℝ) *
        (1 - (H n (k-w) : ℝ) / (2 * H n k)) :=
  numeric_step (H_pos n k) (hilbert_ratio_mono b (Nat.sub_le k w) hkn)
    (H_pos n (k-w)) half (lose_rank hwk b q hq)

variable {m : ℕ}

private def choices (g : Fin m → BoolFn n) :=
  span (ZMod 2) (Set.range (fun j => 1 + g j))

private lemma choices_le {w : ℕ} {g : Fin m → BoolFn n} (hg : ∀ j, g j ∈ degLe n w) :
    choices g ≤ degLe n w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact add_mem (one_deg n w) (hg j)

private lemma choices_kill (g : Fin m → BoolFn n) {q : BoolFn n} (hq : q ∈ choices g) :
    q * (∏ j, g j) = 0 := by
  unfold choices at hq
  induction hq using Submodule.span_induction with
  | mem y h =>
    obtain ⟨j, rfl⟩ := h
    rw [← Finset.mul_prod_erase _ _ (mem_univ j), ← mul_assoc, ann, zero_mul]
  | zero => exact zero_mul _
  | add u v _ _ hu hv => rw [add_mul, hu, hv, add_zero]
  | smul r x _ hx => rw [smul_mul_assoc, hx, smul_zero]

private lemma active_point (g : Fin m → BoolFn n) {b : BoolFn n}
    (hb : b * (∏ j, g j) = 0) (V : Submodule (ZMod 2) (BoolFn n))
    (x : Cube n) (hx : ∃ f ∈ mulSubspace b V, f x = 1) :
    ∃ q ∈ choices g, q x = 1 := by
  obtain ⟨f, hf, hfx⟩ := hx
  obtain ⟨u, _, rfl⟩ := mul_mem_iff.mp hf
  rw [Pi.mul_apply] at hfx
  have bx : b x ≠ 0 := fun h => zero_ne_one (by simpa only [h, zero_mul] using hfx)
  have tx := congrFun hb x
  rw [Pi.mul_apply, Finset.prod_apply, Pi.zero_apply] at tx
  have hz := (mul_eq_zero.mp tx).resolve_left bx
  have hz' : ¬∀ j ∈ (univ : Finset (Fin m)), g j x ≠ 0 :=
    fun h => (Finset.prod_ne_zero_iff.mpr h) hz
  push Not at hz'
  obtain ⟨j, _, h⟩ := hz'
  refine ⟨1 + g j, subset_span ⟨j, rfl⟩, ?_⟩
  rw [Pi.add_apply, Pi.one_apply, h, add_zero]


/-! ## Lemma 4.9 for a single block -/

private lemma frac_nonneg (n k w : ℕ) :
    (0 : ℝ) ≤ 1 - (H n (k - w) : ℝ) / (2 * H n k) := by
  have hk : (0 : ℝ) < H n k := by exact_mod_cast H_pos n k
  have hj : (H n (k - w) : ℝ) ≤ H n k := by exact_mod_cast H_mono n (Nat.sub_le k w)
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * H n k)).mpr
  linarith

/-- The approximator need not lie in degree k. Each step appends a factor
1 + q with q in the span of the complementary input factors. The initial
approximator is the empty product, so the conclusion also holds for r = 0. -/
theorem product_approximator {w k : ℕ} (_hw : 1 ≤ w) (hwk : w ≤ k) (hkn : k ≤ n)
    (r : ℕ) (g : Fin m → BoolFn n) (hg : ∀ i, g i ∈ degLe n w) :
    let T := ∏ i, g i
    ∃ a ∈ degLe n (r * w), a * T = T ∧
      (finrank (ZMod 2) (mulSubspace (T + a) (degLe n k)) : ℝ) ≤
        (H n k : ℝ) * (1 - (H n (k-w) : ℝ) / (2 * H n k)) ^ r := by
  intro T
  induction r with
  | zero =>
    refine ⟨1, one_deg n _, one_mul _, ?_⟩
    rw [pow_zero, mul_one]
    exact_mod_cast rank_le_H (T + 1) k
  | succ r ih =>
    obtain ⟨a, ha, haT, err⟩ := ih
    have hb : (T + a) * T = 0 := by
      rw [add_mul, haT, add_comm]
      simpa only [add_mul, one_mul] using ann T
    obtain ⟨q, hq, half⟩ :=
      half_rank (mulSubspace (T + a) (degLe n (k-w))) (choices g)
        (active_point g hb (degLe n (k-w)))
    have qdeg : q ∈ degLe n w := choices_le hg hq
    have qT : q * T = 0 := choices_kill g hq
    have fixed : (1 + q) * T = T := by rw [add_mul, one_mul, qT, add_zero]
    refine ⟨a * (1 + q), ?_, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact mul_deg ha (add_mem (one_deg n w) qdeg)
    · rw [mul_assoc, fixed, haT]
    · have he : T + a * (1 + q) = (1 + q) * (T + a) := by
        rw [mul_add (1 + q) T a, fixed, mul_comm a]
      rw [he, pow_succ, ← mul_assoc]
      exact (contract hwk hkn (T + a) q qdeg half).trans
        (mul_le_mul_of_nonneg_right err (frac_nonneg n k w))

end SemanticD4Core

end

end

/-! ### M4 statement check for v2 Lemma 3
The original M1 result above suffices for the transfer. This additional public
form exposes the factor witnesses and in particular the empty product for r=0.
It is in the same module to reuse the original private averaging lemmas. -/
@[expose] public section
noncomputable section
open Finset Module Submodule

namespace SemanticD4Core

theorem product_approximator_factored {n m w k : ℕ} (_hw : 1 ≤ w) (hwk : w ≤ k) (hkn : k ≤ n)
    (r : ℕ) (g : Fin m → BoolFn n) (hg : ∀ i, g i ∈ degLe n w) :
    let T := ∏ i, g i
    ∃ q : Fin r → BoolFn n,
      (∀ i, q i ∈ span (ZMod 2) (Set.range (fun j => 1 + g j))) ∧
      let a := ∏ i, (1 + q i)
      a ∈ degLe n (r*w) ∧ a*T = T ∧
      (finrank (ZMod 2) (mulSubspace (T + a) (degLe n k)) : ℝ) ≤
        (H n k : ℝ) * (1 - (H n (k-w) : ℝ) / (2 * H n k)) ^ r := by
  intro T
  induction r with
  | zero =>
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,?_⟩
    simp only [Finset.univ_eq_empty,Finset.prod_empty,one_mul,pow_zero,mul_one]
    exact ⟨one_deg n _, trivial, by exact_mod_cast rank_le_H (T+1) k⟩
  | succ r ih =>
    obtain ⟨u,hu,ha,haT,err⟩ := ih
    let a := ∏ i, (1+u i)
    change a ∈ degLe n (r*w) at ha
    change a*T = T at haT
    have hb : (T+a)*T = 0 := by
      rw [add_mul,haT,add_comm]
      simpa only [add_mul,one_mul] using ann T
    obtain ⟨q,hq,half⟩ := half_rank (mulSubspace (T+a) (degLe n (k-w))) (choices g)
      (active_point g hb (degLe n (k-w)))
    have hdeg := choices_le hg hq
    have hkill : q*T = 0 := choices_kill g hq
    have fixed : (1+q)*T = T := by rw [add_mul,one_mul,hkill,add_zero]
    refine ⟨Fin.cons q u,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero,choices] using hq
      · simpa only [Fin.cons_succ] using hu j
    · have he : (∏ i : Fin (r+1), (1 + Fin.cons q u i)) = a*(1+q) := by
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ]
        exact mul_comm _ _
      rw [he]
      refine ⟨?_,?_,?_⟩
      · rw [Nat.succ_mul]
        exact mul_deg ha (add_mem (one_deg n w) hdeg)
      · rw [mul_assoc,fixed,haT]
      · have hid : T+a*(1+q) = (1+q)*(T+a) := by
          rw [mul_add (1+q) T a,fixed,mul_comm a]
        rw [hid,pow_succ,← mul_assoc]
        exact (contract hwk hkn (T+a) q hdeg half).trans
          (mul_le_mul_of_nonneg_right err (frac_nonneg n k w))

end SemanticD4Core
end
end
