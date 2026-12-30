module

public import SemanticD4.Algebra
public import SemanticD4.Estimate

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

/-! ## Section 2.2. Binary semantic refutations and one common multiplier -/

/-- A displayed product may have arbitrarily many factors. -/
def TopProduct (w : ℕ) (T : BoolFn n) : Prop :=
  ∃ m : ℕ, ∃ g : Fin m → BoolFn n, (∀ j, g j ∈ degLe n w) ∧ T = ∏ j, g j

/-- A list records all occurrences, even when distinct circuits compute
the same function. A unary premise may be used twice. -/
structure Refutation (n w : ℕ) (F : Set (BoolFn n)) where
  last : ℕ
  terms : Fin (last+1) → List (BoolFn n)
  product : ∀ i, ∀ T ∈ terms i, TopProduct w T
  rule : ∀ i, (terms i).sum ∈ F ∨ (terms i).sum = 0 ∨
    ∃ j l, j < i ∧ l < i ∧ Entails (terms j).sum (terms l).sum (terms i).sum
  finalLine : (terms (Fin.last last)).sum = 1

variable {w r k d B : ℕ} {F : Set (BoolFn n)}

open scoped Classical in
def products (π : Refutation n w F) : Finset (BoolFn n) :=
  (Finset.univ.biUnion (fun i => (π.terms i).toFinset)).erase 0

lemma mem_products (π : Refutation n w F) (T : BoolFn n) :
    T ∈ products π ↔ T ≠ 0 ∧ ∃ i, T ∈ π.terms i := by
  classical
  simp [products]

/-- The sharper manuscript measure S_top. -/
def topCount (π : Refutation n w F) : ℕ := (products π).card

/-- Repeated summands cancel in pairs independently of their position. -/
theorem pair_cancel (L M N : List (BoolFn n)) (T : BoolFn n) :
    (L ++ T :: (M ++ T :: N)).sum = (L ++ M ++ N).sum := by
  simp only [List.sum_append, List.sum_cons]
  have h : T + (M.sum + (T + N.sum)) = M.sum + N.sum := by
    rw [add_left_comm T M.sum, ← add_assoc T, dbl, zero_add]
  rw [h, add_assoc]

/-- Codimension of a finite joint kernel is at most the sum of ranks. -/
theorem kernel_bound {ι V E : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E]
    (s : Finset ι) (e : ι → V →ₗ[ZMod 2] E) :
    finrank (ZMod 2) V ≤ finrank (ZMod 2) ↥(s.inf (fun i => (e i).ker)) +
      ∑ i ∈ s, finrank (ZMod 2) (e i).range := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, finrank_top, sum_empty, add_zero]
  | @insert i s hi ih =>
    rw [Finset.inf_insert, Finset.sum_insert hi]
    let L := s.inf fun j => (e j).ker
    have su := Submodule.finrank_sup_add_finrank_inf_eq (e i).ker L
    have sl := Submodule.finrank_le ((e i).ker ⊔ L)
    have kr := (e i).finrank_range_add_finrank_ker
    change finrank (ZMod 2) V ≤ finrank (ZMod 2) ↥((e i).ker ⊓ L) + _
    change finrank (ZMod 2) V ≤ finrank (ZMod 2) L + _ at ih
    omega

def errMap (k : ℕ) (a : BoolFn n → BoolFn n) (T : BoolFn n) :
    degLe n k →ₗ[ZMod 2] BoolFn n :=
  (LinearMap.mulLeft (ZMod 2) (T + a T)).domRestrict (degLe n k)

theorem simultaneous_approximants (π : Refutation n w F)
    (hw : 1 ≤ w) (hwk : 2*w ≤ k) (hkn : 3*k ≤ n) (r : ℕ) :
    ∃ a : BoolFn n → BoolFn n, ∀ T ∈ products π, a T ∈ degLe n (r*w) ∧
      (finrank (ZMod 2) (errMap k a T).range : ℝ) ≤ bound n k w r := by
  classical
  have ex (T : BoolFn n) : ∃ b : BoolFn n, T ∈ products π →
      b ∈ degLe n (r*w) ∧
      (finrank (ZMod 2) (mulSubspace (T+b) (degLe n k)) : ℝ) ≤ bound n k w r := by
    by_cases ht : T ∈ products π
    · obtain ⟨i,hi⟩ := ((mem_products π T).mp ht).2
      obtain ⟨m,g,hg,rfl⟩ := π.product i T hi
      obtain ⟨b,hb,_,hb'⟩ := product_approximator hw (by omega : w ≤ k)
        (by omega : k ≤ n) r g hg
      exact ⟨b,fun _ => ⟨hb, hb'.trans (error_estimate hw hwk hkn r)⟩⟩
    exact ⟨0,fun t => (ht t).elim⟩
  choose a ha using ex
  refine ⟨a, fun T ht => ⟨(ha T ht).1, ?_⟩⟩
  rw [errMap, LinearMap.range_domRestrict]
  exact (ha T ht).2

/-- The same a(T) is used for every occurrence. The list proof keeps
multiplicities literally, so cancellation is handled by the field. -/
theorem scaled_degree (π : Refutation n w F) (a : BoolFn n → BoolFn n)
    (ha : ∀ T ∈ products π, a T ∈ degLe n (r*w)) (f : degLe n k)
    (hf : f ∈ (products π).inf (fun T => (errMap k a T).ker)) (i : Fin (π.last+1)) :
    f.val * (π.terms i).sum ∈ degLe n (k+r*w) := by
  have each (T : BoolFn n) (ht : T ∈ π.terms i) :
      f.val * T ∈ degLe n (k+r*w) := by
    by_cases ez : T = 0
    · simp [ez]
    have mem := (mem_products π T).mpr ⟨ez,i,ht⟩
    have sub : (products π).inf (fun T => (errMap k a T).ker) ≤ (errMap k a T).ker :=
      Finset.inf_le mem
    have he : (T + a T) * f.val = 0 := LinearMap.mem_ker.mp (sub hf)
    rw [mul_comm, mul_add] at he
    have eq : f.val * T = f.val * a T := by
      exact add_right_cancel (he.trans (dbl (f.val * a T)).symm)
    rw [eq]
    exact mul_deg f.property (ha _ mem)
  suffices aux : ∀ L : List (BoolFn n), (∀ t ∈ L, f.val*t ∈ degLe n (k+r*w)) →
      f.val * L.sum ∈ degLe n (k+r*w) from aux _ each
  intro L
  induction L with
  | nil => simp
  | cons t L ih =>
    intro h
    rw [List.sum_cons, mul_add]
    exact add_mem (h t (by simp)) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem common_multiplier (π : Refutation n w F) (hF : ∀ G ∈ F, G ∈ degLe n d)
    (f : degLe n k) (a : BoolFn n → BoolFn n)
    (ha : ∀ T ∈ products π, a T ∈ degLe n (r*w))
    (hf : f ∈ (products π).inf (fun T => (errMap k a T).ker)) :
    Derives F (3*(k + max d (r*w))) f.val := by
  let D := k + max d (r*w)
  have deg (i) : f.val * (π.terms i).sum ∈ degLe n D :=
    deg_mono (Nat.add_le_add_left (le_max_right _ _) k) (scaled_degree π a ha f hf i)
  have all (i) : Derives F (3*D) (f.val * (π.terms i).sum) := by
    induction i using (Finite.wellFounded_of_trans_of_irrefl
      ((· < ·) : Fin (π.last+1) → Fin (π.last+1) → Prop)).induction with
    | h i ih =>
      rcases π.rule i with ax | z | ⟨j,l,hj,hl,sem⟩
      · have hd := hF _ ax
        exact pc_multiply (.input ax (deg_mono (by unfold D; omega) hd)) hd
          f.property (by unfold D; omega)
      · rw [z, mul_zero]; exact .zero
      · exact simulate (scaled_entails f.val sem) (ih j hj) (ih l hl) (deg j) (deg l) (deg i)
  simpa only [π.finalLine, mul_one] using all (Fin.last π.last)

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- R restricted to the test degree. -/
def restrictR (R : degLe n B →ₗ[ZMod 2] W) (h : k ≤ B) :=
  R.comp (Submodule.inclusion (deg_mono h))

theorem restricted_rank_bound (π : Refutation n w F) (hF : ∀ G ∈ F, G ∈ degLe n d)
    (R : degLe n (3*(k+max d (r*w))) →ₗ[ZMod 2] W)
    (hR : IsPseudoReduction n (3*(k+max d (r*w))) F R)
    (a : BoolFn n → BoolFn n) (ha : ∀ T ∈ products π, a T ∈ degLe n (r*w)) :
    finrank (ZMod 2) (restrictR R (k:=k) (by omega)).range ≤
      ∑ T ∈ products π, finrank (ZMod 2) (errMap k a T).range := by
  let L := (products π).inf fun T => (errMap k a T).ker
  let ρ := restrictR R (k:=k) (by omega)
  have sub : L ≤ ρ.ker := by
    intro f hf
    have hz := degree_soundness hR (common_multiplier π hF f a ha hf)
    apply LinearMap.mem_ker.mpr
    exact (zeros_iff R (deg_mono (by omega) f.property)).mp hz
  have lb := kernel_bound (products π) (errMap k a)
  have rk := ρ.finrank_range_add_finrank_ker
  have lt := Submodule.finrank_mono sub
  change finrank (ZMod 2) (degLe n k) ≤ finrank (ZMod 2) L + _ at lb
  change finrank (ZMod 2) ρ.range ≤ _
  omega

/-- Proposition 2, equations (10)–(11), with the exponential on the left.
The count is the number of distinct nonzero top functions. -/
theorem size_from_rank (π : Refutation n w F) (hF : ∀ G ∈ F, G ∈ degLe n d)
    (hw : 1 ≤ w) (hwk : 2*w ≤ k) (r : ℕ)
    (hB : 3*(k + max d (r*w)) ≤ n)
    (R : degLe n (3*(k + max d (r*w))) →ₗ[ZMod 2] W)
    (hR : IsPseudoReduction n (3*(k + max d (r*w))) F R) :
    (2:ℝ) * topCount π * n.choose k * Real.exp (-(r / 4 : ℝ) * ((k:ℝ)/(2*n))^w) ≥
      (finrank (ZMod 2) (restrictR R (k:=k) (by omega)).range : ℝ) := by
  obtain ⟨a,ha⟩ := simultaneous_approximants π hw hwk (by omega) r
  have h := restricted_rank_bound π hF R hR a (fun t ht => (ha t ht).1)
  refine (Nat.cast_le.mpr h : (_ : ℝ) ≤ _).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _T ∈ products π, bound n k w r := sum_le_sum (fun t ht => (ha t ht).2)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; unfold topCount bound; ring

/-- Equation in the proof of Proposition 2. Only the nonzero functions with
odd occurrence count remain. No syntactic equality of the factors is assumed. -/
theorem odd_multiplicity (L : List (BoolFn n)) :
    L.sum = ∑ T ∈ L.toFinset.erase 0 with Odd (L.count T), T := by
  classical
  have counts (S : Finset (BoolFn n)) (l : List (BoolFn n)) (hs : ∀ t ∈ l, t ∈ S) :
      l.sum = ∑ t ∈ S, l.count t • t := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have ht := hs t (List.mem_cons_self ..)
      rw [List.sum_cons, ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))]
      have eq (u : BoolFn n) : (t::l).count u • u =
          (if t = u then u else 0) + l.count u • u := by
        by_cases htu : t = u
        · subst u; simp [add_smul, add_comm]
        · simp [htu]
      simp_rw [eq,Finset.sum_add_distrib]
      simp [ht]
  have parity (t : BoolFn n) : L.count t • t = if Odd (L.count t) then t else 0 := by
    split
    · rename_i ho
      obtain ⟨k,hk⟩ := ho
      rw [hk,add_smul,mul_comm 2, mul_smul,two_smul,dbl,smul_zero,one_smul,zero_add]
    · rename_i hn
      obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hn
      rw [hk, add_smul, ← smul_add, dbl, smul_zero]
  rw [counts L.toFinset L (fun _ h => List.mem_toFinset.mpr h), Finset.sum_filter]
  simp_rw [← parity]
  by_cases h : (0 : BoolFn n) ∈ L.toFinset
  · rw [sum_erase_eq_sub h, smul_zero, sub_zero]
  · rw [erase_eq_of_notMem h]

/-- For transfer to total circuit size it suffices to retain the evaluations
of the counted rooted subcircuits and the root of each top-product occurrence.
Different roots may evaluate to the same function, even across proof lines. -/
structure RootAccounting (π : Refutation n w F) where
  size : ℕ
  eval : Fin size → BoolFn n
  covers : ∀ i, ∀ T ∈ π.terms i, ∃ root, eval root = T

theorem top_le_size (π : Refutation n w F) (roots : RootAccounting π) :
    topCount π ≤ roots.size := by
  classical
  have sub : products π ⊆ univ.image roots.eval := by
    intro T ht
    obtain ⟨i,hi⟩ := ((mem_products π T).mp ht).2
    obtain ⟨root,e⟩ := roots.covers i T hi
    exact mem_image.mpr ⟨root,mem_univ _,e⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem circuit_size_from_rank (π : Refutation n w F) (roots : RootAccounting π)
    (hF : ∀ G ∈ F, G ∈ degLe n d)
    (hw : 1 ≤ w) (hwk : 2*w ≤ k) (r : ℕ)
    (hB : 3*(k + max d (r*w)) ≤ n)
    (R : degLe n (3*(k + max d (r*w))) →ₗ[ZMod 2] W)
    (hR : IsPseudoReduction n (3*(k + max d (r*w))) F R) :
    (2:ℝ) * roots.size * n.choose k * Real.exp (-(r / 4 : ℝ) * ((k:ℝ)/(2*n))^w) ≥
      (finrank (ZMod 2) (restrictR R (k:=k) (by omega)).range : ℝ) := by
  refine (size_from_rank π hF hw hwk r hB R hR).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (top_le_size π roots)) (by norm_num))
    (by positivity)) (Real.exp_pos _).le

end SemanticD4Core.D4
end
end

