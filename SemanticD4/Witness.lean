module

public import SemanticD4.Prefix

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

open scoped Classical
open Real (exp)
variable {m s k ℓ w : ℕ} {F : CNF n m} {A : Vars n} {J U : Blocks m}

/-- No nontrivial cut of the clause intersection graph has empty edge boundary. -/
def Joined (F : CNF n m) (J : Blocks m) :=
  J.Nonempty ∧ ∀ U : Blocks m, U.Nonempty → U ⊂ J →
    ¬ Disjoint (neighbors F U) (neighbors F (J \ U))

def witnesses (F : CNF n m) (s : ℕ) := univ.filter fun J => Joined F J ∧ J.card ≤ s

lemma bdry_of_split (hu : U ⊆ J) (hd : Disjoint (neighbors F U) (neighbors F (J \ U))) :
    boundary F U ⊆ boundary F J := by
  intro i hi
  obtain ⟨u,hU,hv,uq⟩ := mem_bdry.mp hi
  refine mem_bdry.mpr ⟨u,hu hU,hv,fun v hj hh => uq v ?_ hh⟩
  by_contra h
  exact disjoint_left.mp hd (mem_neigh.mpr ⟨u,hU,hv⟩)
    (mem_neigh.mpr ⟨v,mem_sdiff.mpr ⟨hj,h⟩,hh⟩)

/-- A minimum-cardinality nonempty witness is connected, even with repeated clauses. -/
theorem connected_witness_reduction (F : CNF n m) (s : ℕ) (A : Vars n) :
    supp F s A = ∅ ↔ ∀ J ∈ witnesses F s, ¬ boundary F J ⊆ A := by
  constructor
  · intro h J hj he
    obtain ⟨⟨⟨u,hu⟩,_⟩,hs⟩ := (mem_filter.mp hj).2
    exact (eq_empty_iff_forall_notMem.mp h u) (witness_subset hs he hu)
  intro h
  by_contra ne
  obtain ⟨u,hu⟩ := ne_empty_iff_nonempty.mp ne
  obtain ⟨J,hj,hb,hU⟩ := mem_supp.mp hu
  let T := univ.filter fun V : Blocks m => V.Nonempty ∧ V.card ≤ s ∧ boundary F V ⊆ A
  have ht : T.Nonempty := ⟨J,mem_filter.mpr ⟨mem_univ _,⟨u,hU⟩,hj,hb⟩⟩
  obtain ⟨V,hV,hmin⟩ := exists_min_image T card ht
  obtain ⟨hv,hs,he⟩ := (mem_filter.mp hV).2
  apply h V _ he
  refine mem_filter.mpr ⟨mem_univ _,⟨hv, fun U hU hlt hd => ?_⟩,hs⟩
  have ha := card_lt_card hlt
  exact ha.not_ge (hmin U (mem_filter.mpr ⟨mem_univ _,hU,ha.le.trans hs,
    (bdry_of_split hlt.1 hd).trans he⟩))

def risk (F : CNF n m) (s : ℕ) (p : ℝ) :=
  ∑ J ∈ witnesses F s, p^(boundary F J).card

theorem connected_harris {p c : ℝ} (he : Expands F s c) (hp : 0 ≤ p) (hq : p ≤ 1/2) :
    exp (-2*risk F s p) ≤ bern p (fun A => supp F s A = ∅) := by
  let g (J : Blocks m) (A : Vars n) := ¬ boundary F J ⊆ A
  have h := harris_decreasing_prod hp (show p ≤ 1 by linarith) (witnesses F s) g
    (fun _ _ _ _ hsub ht h' => ht (h'.trans hsub))
  have hid : (fun A => supp F s A = ∅) = (fun A => ∀ J ∈ witnesses F s, g J A) :=
    funext fun A => propext (connected_witness_reduction F s A)
  rw [hid]
  refine le_trans ?_ h
  unfold risk
  rw [mul_sum,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro J hj
  dsimp only [g]
  rw [bern_avoid]
  obtain ⟨hc,hs⟩ := (mem_filter.mp hj).2
  have hjp := card_pos.mpr hc.1
  have hb := he.bound J hjp hs
  have hb' : 1 ≤ (boundary F J).card := by
    have ht : (0:ℝ) < (boundary F J).card := lt_of_lt_of_le
      (mul_pos he.c_pos (by positivity)) hb
    exact_mod_cast ht
  apply exp_neg_two_le (pow_nonneg hp _)
  exact (pow_le_pow_of_le_one hp (by linarith) hb').trans (by simpa using hq)

theorem safe_fraction {x c : ℝ} (he : Expands F s c) (hx : 0 ≤ x) (hx' : 2*x ≤ 1/2)
    (a : ℝ) (ℓ : ℕ) (hr : 2*risk F s (2*x) ≤ a*x^ℓ*n) (hn : 1 ≤ (x/4-a*x^ℓ)*n) :
    (1/2:ℝ)*exp (-a*x^ℓ*n) ≤ ((safeLevel F s ⌊x*n⌋₊).card:ℝ) / n.choose ⌊x*n⌋₊ := by
  have hd : Down (fun A => supp F s A = ∅) := by
    intro A B h hb
    exact subset_empty.mp ((supp_mono h).trans hb.subset)
  have eq : safeLevel F s ⌊x*n⌋₊ = levelSet (fun A => supp F s A = ∅) ⌊x*n⌋₊ := by
    ext; simp [safeLevel,levelSet]
  rw [eq]
  exact monotone_prefix_extraction hd hx (by linarith) a ℓ
    (le_trans (Real.exp_le_exp.mpr (by linarith)) (connected_harris he (by positivity) hx')) hn

/-- Finite transfer including the exact exponential gain and both floor constraints. -/
theorem cnf_size_from_risk {x c : ℝ} (he : Expands F s c) (hwid : WidthLe F ℓ)
    (hx : 0 ≤ x) (hx' : 2*x ≤ 1/2)
    (a : ℝ) (hr : 2*risk F s (2*x) ≤ a*x^ℓ*n) (hn : 1 ≤ (x/4-a*x^ℓ)*n)
    (π : Refutation n w (axiomsOf F)) (hw : 1 ≤ w) (hk : 2*w ≤ ⌊x*n⌋₊) (r : ℕ)
    (hb : 3 * (⌊x*n⌋₊ + max ℓ (r*w)) ≤ n)
    (hs : 3 * (⌊x*n⌋₊ + max ℓ (r*w)) + 1 ≤ D c s) :
    exp ((r:ℝ)/4 * ((⌊x*n⌋₊:ℝ)/(2*n))^w - a*x^ℓ*n) / 4 ≤ topCount π := by
  have h0 := safe_fraction he hx hx' a ℓ hr hn
  have hc : (0:ℝ) < n.choose ⌊x*n⌋₊ := by exact_mod_cast Nat.choose_pos (by omega : ⌊x*n⌋₊ ≤ n)
  have h1 := ((le_div_iff₀ hc).mp h0).trans (cnf_size_from_safe he hwid π hw hk r hb hs)
  let y := (r:ℝ)/4 * ((⌊x*n⌋₊:ℝ)/(2*n))^w
  have h2 : 1/2 * exp (-a*x^ℓ*n) ≤ 2 * (topCount π:ℝ) * exp (-y) := by
    apply (mul_le_mul_iff_left₀ hc).mp
    exact h1.trans_eq (by dsimp [y]; rw [neg_mul, mul_right_comm])
  change exp (y-a*x^ℓ*n)/4 ≤ _
  rw [sub_eq_add_neg,add_comm y,Real.exp_add,div_le_iff₀ (by norm_num)]
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos y).le
  rw [mul_assoc (2 * (topCount π:ℝ)), ← Real.exp_add,neg_add_cancel,Real.exp_zero] at h3
  rw [← neg_mul, ← neg_mul]
  linarith

end SemanticD4Core.D4
end
end

