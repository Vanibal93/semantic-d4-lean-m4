module

public import SemanticD4.Trees

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

open scoped Classical
open Real (exp)
variable {α : ℝ} {m ℓ j : ℕ}
def Rcount (α : ℝ) (ℓ : ℕ) := exp 1 * α * (ℓ:ℝ)^2

def sets (m j : ℕ) : Finset (Blocks m) := powersetCard j univ

@[simp] lemma mem_sets {J : Blocks m} : J ∈ sets m j ↔ J.card = j := by simp [sets]
@[simp] lemma sets_card (m j : ℕ) : (sets m j).card = m.choose j := by simp [sets]

def joinInd (J : Blocks m) (z : Panel n m ℓ) := ind (Joined (formula z) J)
def countZ (j : ℕ) (z : Panel n m ℓ) := ∑ J ∈ sets m j, joinInd J z
def meanZ (n m ℓ j : ℕ) := avg (countZ (n := n) (m := m) (ℓ := ℓ) j)

lemma countZ_nn (j : ℕ) (z : Panel n m ℓ) : 0 ≤ countZ j z :=
  sum_nonneg fun _ _ => ind_nn _

theorem mean_bound (ha : 0 < α) (hn : ℓ ≤ n) (hl : 3 ≤ ℓ)
    (hm : (m:ℝ) ≤ α*n) (j : ℕ) : meanZ n m ℓ j ≤ n*Rcount α ℓ^j := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hℓ : (1:ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  by_cases hj : j = 0
  · subst j
    have hz (z : Panel n m ℓ) : countZ 0 z = 0 := by
      simp [countZ,sets,joinInd,Joined,ind]
    simp [meanZ,hz,avg]
  have hj0 : 0 < j := Nat.pos_of_ne_zero hj
  have h1 (J : Blocks m) (hs : J ∈ sets m j) :
      avg (joinInd (n := n) (ℓ := ℓ) J) ≤ (j:ℝ)^j * ((ℓ:ℝ)^2/n)^(j-1) := by
    unfold joinInd
    rw [avg_ind,← mem_sets.mp hs]
    exact joined_bound hn J
  have h2 : (m.choose j:ℝ) ≤ (exp 1 * (α*n/j))^j := by
    refine (choose_exp m hj0).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (by positivity)) (by positivity)
  unfold meanZ countZ
  rw [avg_sum (sets m j) (fun J => joinInd J)]
  refine (sum_le_sum h1).trans ?_
  rw [sum_const,nsmul_eq_mul,sets_card]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (j:ℝ)^j*((ℓ:ℝ)^2/n)^(j-1))).trans ?_
  have h3 : ((ℓ:ℝ)^2/n)^(j-1) ≤ n * ((ℓ:ℝ)^2/n)^j := by
    nth_rw 2 [← Nat.sub_add_cancel hj0]
    rw [pow_succ _ (j-1),mul_left_comm (n:ℝ),show (n:ℝ)*((ℓ:ℝ)^2/n) = (ℓ:ℝ)^2 by field_simp]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hℓ)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3
    (show 0 ≤ (j:ℝ)^j by positivity)) (by positivity : 0 ≤ (exp 1 * (α*n/j))^j)).trans_eq ?_
  rw [show Rcount α ℓ = exp 1 * (α*n/j) * (j:ℝ) * ((ℓ:ℝ)^2/n) by unfold Rcount; field_simp]
  simp only [mul_pow]
  ring

def moment2 {Ω : Type} [Fintype Ω] (f : Ω → ℝ) := avg (fun z => (f z - avg f)^2)
def covariance {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) :=
  avg (fun z => f z*g z) - avg f * avg g

lemma variance_sum {Ω ι : Type} [Fintype Ω] (h : 0 < Fintype.card Ω)
    (S : Finset ι) (f : ι → Ω → ℝ) :
    moment2 (fun z => ∑ i ∈ S, f i z) =
      ∑ pair ∈ S ×ˢ S, covariance (f pair.1) (f pair.2) := by
  let X (z : Ω) := ∑ i ∈ S, f i z
  have e : moment2 X = avg (fun z => X z * X z) - avg X * avg X := by
    have he (z) : (X z - avg X)^2 = X z * X z - (2 * avg X) * X z + (avg X)^2 := by ring
    unfold moment2
    simp_rw [he]
    rw [avg_add,avg_sub,avg_const h,avg_mul]
    ring
  rw [show (fun z => ∑ i ∈ S, f i z) = X from rfl,e]
  have ha : (fun z => X z * X z) = (fun z =>
      ∑ pair ∈ S ×ˢ S, f pair.1 z * f pair.2 z) := by
    ext z
    simp only [X,sum_product,← mul_sum,← sum_mul]
  rw [ha,avg_sum (S ×ˢ S) (fun pair z => f pair.1 z * f pair.2 z)]
  simp only [covariance,sum_sub_distrib]
  congr 1
  unfold X
  rw [avg_sum S f,sum_product]
  simp only [← mul_sum,← sum_mul]

def allPairs (m j : ℕ) :=
  ((sets m j) ×ˢ (sets m j)).filter (fun t => ¬ Disjoint t.1 t.2)
def coverOf (t : Blocks m × Blocks m) := t.1 ∪ t.2

lemma pair_count (U : Blocks m) (j : ℕ) :
    ((allPairs m j).filter (fun t => coverOf t = U)).card ≤ 3^U.card := by
  let code (t : Blocks m × Blocks m) (i : ↥U) : Fin 3 :=
    if i.val ∈ t.1 then if i.val ∈ t.2 then 2 else 0 else 1
  let S := (allPairs m j).filter fun t => coverOf t = U
  have h1 (t) (ht : t ∈ S) (i : Fin m) :
      i ∈ t.1 ↔ ∃ hi : i ∈ U, code t ⟨i,hi⟩ ≠ 1 := by
    have he : t.1 ∪ t.2 = U := (mem_filter.mp ht).2
    constructor
    · intro h
      refine ⟨he ▸ mem_union_left _ h,?_⟩
      by_cases h2 : i ∈ t.2 <;> simp [code,h,h2]
    · rintro ⟨hi,h⟩
      by_contra h'
      simp [code,h'] at h
  have h2 (t) (ht : t ∈ S) (i : Fin m) :
      i ∈ t.2 ↔ ∃ hi : i ∈ U, code t ⟨i,hi⟩ ≠ 0 := by
    have he : t.1 ∪ t.2 = U := (mem_filter.mp ht).2
    constructor
    · intro h
      refine ⟨he ▸ mem_union_right _ h,?_⟩
      by_cases h1 : i ∈ t.1 <;> simp [code,h,h1]
    · rintro ⟨hi,h⟩
      by_contra h'
      have h1 : i ∈ t.1 := (mem_union.mp (he.symm ▸ hi)).resolve_right h'
      simp [code,h',h1] at h
  have hinj : Set.InjOn code (↑S) := by
    intro t ht u hu h
    exact Prod.ext (Finset.ext fun i => by rw [h1 t ht,h1 u hu,h])
      (Finset.ext fun i => by rw [h2 t ht,h2 u hu,h])
  simpa using (card_le_card_of_injOn code (t := univ) (fun _ _ => mem_univ _) hinj)

lemma covariance_join (hn : ℓ ≤ n) (U V : Blocks m) :
    covariance (joinInd (n:=n) (ℓ:=ℓ) U) (joinInd V) ≤
    if ¬Disjoint U V then avg (joinInd (n:=n) (ℓ:=ℓ) (U ∪ V)) else 0 := by
  unfold covariance
  split
  next h =>
    refine (sub_le_self _ (mul_nonneg ?_ ?_)).trans ?_
    · unfold joinInd; rw [avg_ind]; exact chance_nn _
    · unfold joinInd; rw [avg_ind]; exact chance_nn _
    apply avg_le
    intro z
    unfold joinInd
    rw [← ind_and]
    by_cases he : Joined (formula z) U ∧ Joined (formula z) V
    · rw [ind_true (joined_union he.1 he.2 h)]
      exact ind_le _
    · rw [ind_false he]
      exact ind_nn _
  next h =>
    rw [avg_independent (f := joinInd U) (g := joinInd V) (draw_pos hn) (joined_reads U) (joined_reads V) (not_not.mp h)]
    exact sub_self _ |>.le

lemma pairs_estimate (hn : ℓ ≤ n) (j : ℕ) :
    moment2 (countZ (n:=n) (m:=m) (ℓ:=ℓ) j) ≤
    ∑ u ∈ range (2*j), (3:ℝ)^u * meanZ n m ℓ u := by
  let e (J : Blocks m) := avg (joinInd (n:=n) (ℓ:=ℓ) J)
  have he (J) : 0 ≤ e J := by unfold e joinInd; rw [avg_ind]; exact chance_nn _
  have h0 : moment2 (countZ (n:=n) (m:=m) (ℓ:=ℓ) j) ≤
      ∑ t ∈ allPairs m j, e (coverOf t) := by
    unfold countZ allPairs
    rw [variance_sum (panel_pos m hn) _ (fun i => joinInd i),sum_filter]
    exact sum_le_sum fun t _ => covariance_join hn t.1 t.2
  let S := (univ : Finset (Blocks m)).filter fun U => U.card < 2*j
  have hs (t) (h : t ∈ allPairs m j) : coverOf t ∈ S := by
    obtain ⟨ht,hd⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    have hc := card_union_add_card_inter t.1 t.2
    have hi := card_pos.mpr (ne_empty_iff_nonempty.mp
      (mt disjoint_iff_inter_eq_empty.mpr hd))
    rw [mem_sets.mp ha,mem_sets.mp hb] at hc
    exact mem_filter.mpr ⟨mem_univ _,by unfold coverOf; omega⟩
  refine h0.trans ?_
  rw [← sum_fiberwise_of_maps_to hs]
  have h1 (U) (_hu : U ∈ S) :
      (∑ t ∈ allPairs m j with coverOf t = U, e (coverOf t)) ≤ (3:ℝ)^U.card * e U := by
    rw [sum_congr rfl (g := fun _ => e U) (fun _ h => congrArg e (mem_filter.mp h).2),
      sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast pair_count U j) (he U)
  refine (sum_le_sum h1).trans ?_
  have hmap (U) (h : U ∈ S) : U.card ∈ range (2*j) := mem_range.mpr (mem_filter.mp h).2
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) hmap]
  apply sum_le_sum
  intro u hu
  rw [show S.filter (fun a => a.card = u) = sets m u by
    ext a; simp [S]; exact fun h => h ▸ mem_range.mp hu]
  unfold meanZ countZ
  rw [avg_sum (sets m u) (fun i => joinInd i),mul_sum]
  exact le_of_eq (sum_congr rfl (fun U h => by rw [mem_sets.mp h]))

theorem variance_bound (ha : 0 < α) (hn : ℓ ≤ n) (hl : 3 ≤ ℓ)
    (hm : (m:ℝ) ≤ α*n) (hR : 1 ≤ Rcount α ℓ) (j : ℕ) :
    moment2 (countZ (n:=n) (m:=m) (ℓ:=ℓ) j) ≤
      n * 9^j * Rcount α ℓ^(2*j) := by
  let b := 3*Rcount α ℓ
  have hb : 2 ≤ b := by unfold b; linarith
  have hsum : (∑ u ∈ range (2*j), b^u) ≤ b^(2*j) := by
    have h0 : 0 ≤ ∑ u ∈ range (2*j), b^u := sum_nonneg fun _ _ => pow_nonneg (by linarith) _
    exact (le_mul_of_one_le_right h0 (show 1 ≤ b-1 by linarith)).trans
      ((geom_sum_mul b (2*j)).le.trans (by linarith))
  refine (pairs_estimate hn j).trans ?_
  calc
    _ ≤ ∑ u ∈ range (2*j), (n:ℝ) * b^u := by
      apply sum_le_sum
      intro u _
      exact (mul_le_mul_of_nonneg_left (mean_bound ha hn hl hm u)
        (show (0:ℝ) ≤ 3^u by positivity)).trans_eq (by unfold b; rw [mul_pow]; ring)
    _ ≤ n * b^(2*j) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by unfold b; rw [mul_pow,pow_mul (3:ℝ)]; norm_num; ring

theorem count_failure (ha : 0 < α) (hn : ℓ ≤ n) (hl : 3 ≤ ℓ)
    (hm : (m:ℝ) ≤ α*n) (hR : 1 ≤ Rcount α ℓ) (j : ℕ) :
    chance (fun z : Panel n m ℓ => 2*n*Rcount α ℓ^j < countZ j z) ≤ 9^j / (n:ℝ) := by
  have hp : 0 < n := by omega
  have hR' : 0 < Rcount α ℓ := by linarith
  let d := (n:ℝ) * Rcount α ℓ^j
  have hd : 0 < d := by unfold d; positivity
  let X : Panel n m ℓ → ℝ := countZ j
  have h (z) (hz : 2*n*Rcount α ℓ^j < X z) : d^2 < (X z - avg X)^2 := by
    have he : avg X ≤ d := mean_bound ha hn hl hm j
    have h1 : d < X z - avg X := by unfold d at *; linarith
    nlinarith
  refine (chance_le h).trans ((finite_markov _ (fun _ => sq_nonneg _) (sq_pos_of_pos hd)).trans ?_)
  refine (div_le_div_of_nonneg_right (variance_bound ha hn hl hm hR j) (sq_nonneg d)).trans_eq ?_
  unfold d
  rw [mul_comm 2 j,pow_mul]
  field_simp

end SemanticD4Core.D4
end
end

