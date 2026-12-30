module

public import SemanticD4.Average

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

open scoped Classical
variable {m ℓ : ℕ} {F : CNF n m} {J U : Blocks m} {p q : Fin m → Fin m}

/-- A rooted parent function, proved acyclic by the order of adjoining vertices. -/
inductive Arbor (p : Fin m → Fin m) : Blocks m → Prop
  | root (i : Fin m) (h : p i = i) : Arbor p {i}
  | step {A : Blocks m} (a : Arbor p A) {i : Fin m} (hi : i ∉ A) (hp : p i ∈ A) :
      Arbor p (insert i A)

def Links (F : CNF n m) (p : Fin m → Fin m) (A : Blocks m) :=
  ∀ i ∈ A, i = p i ∨ ¬Disjoint (F i).vars (F (p i)).vars

lemma Arbor.closed (h : Arbor p J) : ∀ i ∈ J, p i ∈ J := by
  induction h with
  | root i h => simp [h]
  | @step A h i hi hp ih =>
    intro u hu
    rcases mem_insert.mp hu with rfl|ha
    · exact mem_insert_of_mem hp
    · exact mem_insert_of_mem (ih _ ha)

lemma Arbor.congr (h : Arbor p J) (he : ∀ i ∈ J, q i = p i) : Arbor q J := by
  induction h with
  | root i h => exact .root i ((he i (mem_singleton_self i)).trans h)
  | @step A h i hi hp ih =>
    exact .step (ih fun u hu => he u (mem_insert_of_mem hu)) hi
      (by rw [he i (mem_insert_self _ _)]; exact hp)

theorem joined_parent (hj : Joined F J) : ∃ p, Arbor p J ∧ Links F p J := by
  let T := J.powerset.filter fun A => ∃ p, Arbor p A ∧ Links F p A
  obtain ⟨r,hr⟩ := hj.1
  have ht : T.Nonempty := by
    refine ⟨{r},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hr),
      id,.root _ rfl,fun _ _ => .inl rfl⟩⟩
  obtain ⟨A,ha,hmax⟩ := exists_max_image T card ht
  obtain ⟨hs,p,hp,hf⟩ := mem_filter.mp ha
  have hne : A.Nonempty := by
    cases hp with
    | root => simp
    | step => simp
  have hsub := mem_powerset.mp hs
  by_cases he : J ⊆ A
  · rw [Subset.antisymm he hsub]; exact ⟨p,hp,hf⟩
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp (hj.2 A hne ⟨hsub,he⟩)
  obtain ⟨u,hu,hvu⟩ := mem_neigh.mp hv
  obtain ⟨i,hi,hvi⟩ := mem_neigh.mp hv'
  obtain ⟨hij,hia⟩ := mem_sdiff.mp hi
  let q := Function.update p i u
  have hq (a) (ha : a ∈ A) : q a = p a :=
    Function.update_of_ne (show a ≠ i by rintro rfl; contradiction) _ _
  have hqi : q i = u := Function.update_self _ _ _
  have hit : insert i A ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hij hsub),q,
      .step (hp.congr hq) hia (by rwa [hqi]),?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · rw [hqi]
      exact .inr (not_disjoint_iff.mpr ⟨_,hvi,hvu⟩)
    · rw [hq a ha]
      exact hf _ ha
  have hh := hmax _ hit
  rw [card_insert_of_notMem hia] at hh
  omega

theorem joined_vars (hj : Joined F J) (hw : WidthLe F ℓ) :
    (neighbors F J).card + J.card ≤ ℓ*J.card + 1 := by
  obtain ⟨p,hp,hf⟩ := joined_parent hj
  clear hj
  induction hp with
  | root i => simpa [neighbors] using hw i
  | @step A h i hi hp ih =>
    have ih' := ih (fun u hu => hf _ (mem_insert_of_mem hu))
    have hd := (hf i (mem_insert_self ..)).resolve_left (by intro he; exact hi (he.symm ▸ hp))
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hd
    have h1 : 0 < ((F i).vars ∩ neighbors F A).card := card_pos.mpr
      ⟨v,mem_inter.mpr ⟨hv,mem_neigh.mpr ⟨_,hp,hv'⟩⟩⟩
    have h2 := card_union_add_card_inter (F i).vars (neighbors F A)
    have h3 := hw i
    rw [show neighbors F (insert i A) = (F i).vars ∪ neighbors F A by simp [neighbors],
      card_insert_of_notMem hi,mul_add,mul_one]
    omega

lemma joined_side {A : Blocks m} (hj : Joined F J) (hs : J ⊆ U)
    (hd : Disjoint (neighbors F A) (neighbors F (U \ A))) :
    J ⊆ A ∨ Disjoint J A := by
  by_cases h : J ⊆ A
  · exact .inl h
  right
  by_contra hn
  have he : (J ∩ A).Nonempty := by
    obtain ⟨u,hu,ha⟩ := not_disjoint_iff.mp hn
    exact ⟨u,mem_inter.mpr ⟨hu,ha⟩⟩
  have hlt : J ∩ A ⊂ J := ⟨inter_subset_left,fun hh => h (hh.trans inter_subset_right)⟩
  apply hj.2 _ he hlt
  apply Disjoint.mono (neigh_mono inter_subset_right) (neigh_mono _) hd
  intro u hu
  obtain ⟨hj,h'⟩ := mem_sdiff.mp hu
  exact mem_sdiff.mpr ⟨hs hj,fun ha => h' (mem_inter.mpr ⟨hj,ha⟩)⟩

theorem joined_union (hj : Joined F J) (hu : Joined F U) (hov : ¬Disjoint J U) :
    Joined F (J ∪ U) := by
  refine ⟨hj.1.mono subset_union_left,fun A ha hs hd => ?_⟩
  obtain ⟨u,h1,h2⟩ := not_disjoint_iff.mp hov
  rcases joined_side hj subset_union_left hd with h|h <;>
    rcases joined_side hu subset_union_right hd with k|k
  · exact hs.2 (union_subset h k)
  · exact disjoint_left.mp k h2 (h h1)
  · exact disjoint_left.mp h h1 (k h2)
  · obtain ⟨v,hv⟩ := ha
    rcases mem_union.mp (hs.1 hv) with h'|h'
    · exact disjoint_left.mp h h' hv
    · exact disjoint_left.mp k h' hv

lemma joined_reads (J : Blocks m) :
    Reads J (fun z : Panel n m ℓ => ind (Joined (formula z) J)) := by
  intro x y h
  have he (A : Blocks m) (ha : A ⊆ J) : neighbors (formula x) A = neighbors (formula y) A :=
    biUnion_congr rfl fun i hi => by rw [show formula x i = formula y i by simp [formula,h i (ha hi)]]
  apply congrArg ind
  unfold Joined
  congr 1
  apply propext
  apply forall_congr'
  intro A
  exact ⟨fun a b c => by rw [← he A c.1,← he _ sdiff_subset]; exact a b c,
    fun a b c => by rw [he A c.1,he _ sdiff_subset]; exact a b c⟩

lemma variable_hit (hn : ℓ ≤ n) (i : Fin n) :
    chance (fun z : Draw n ℓ => i ∈ (clauseOf z).vars) = (ℓ:ℝ)/n := by
  have hp : 0 < n := Nat.pos_of_ne_zero (by intro h; have := i.isLt; omega)
  have he := chance_not (fun z : Draw n ℓ => i ∈ (clauseOf z).vars) (draw_pos hn)
  have h : (fun z : Draw n ℓ => i ∉ (clauseOf z).vars) =
      (fun z => (clauseOf z).vars ⊆ univ.erase i) := by
    ext z
    simp [subset_erase]
  rw [h, single_inside,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at he
  have hc : (n-1).choose ℓ * n = n.choose ℓ * (n-ℓ) := by
    simpa [Nat.sub_add_cancel hp] using Nat.choose_mul_succ_eq (n-1) ℓ
  have hc' : ((n-1).choose ℓ:ℝ) * n = n.choose ℓ * ((n:ℝ)-ℓ) := by
    simpa [Nat.cast_sub hn] using congrArg (Nat.cast : ℕ → ℝ) hc
  have hn' := Nat.choose_pos hn
  have eq : ((n-1).choose ℓ:ℝ) / n.choose ℓ = 1-(ℓ:ℝ)/n := by field_simp; linarith
  linarith

lemma parent_hit (hn : ℓ ≤ n) (u : Fin m) (b : Draw n ℓ) :
    chance (fun z : Panel n m ℓ => ¬Disjoint (formula z u).vars (clauseOf b).vars) ≤
      (ℓ:ℝ)^2/n := by
  let P (i : Fin n) (z : Panel n m ℓ) := i ∈ (formula z u).vars
  have hh (i) : chance (P i) = (ℓ:ℝ)/n := by
    have h := iid_on {u} (fun z : Draw n ℓ => i ∈ (clauseOf z).vars) (draw_pos hn)
    simpa [variable_hit hn,P,formula,Panel] using h
  refine (chance_le ?_).trans ((chance_union (clauseOf b).vars P).trans ?_)
  · intro z hz
    obtain ⟨i,hi,hb⟩ := not_disjoint_iff.mp hz
    exact ⟨i,hb,hi⟩
  · simp_rw [hh]
    rw [sum_const,nsmul_eq_mul,show (clauseOf b).vars.card = ℓ from scope_card _]
    exact le_of_eq (by ring)

lemma Arbor.nonempty (h : Arbor p J) : J.Nonempty := by
  cases h <;> simp

theorem links_bound (hn : ℓ ≤ n) (ha : Arbor p J) :
    chance (fun z : Panel n m ℓ => Links (formula z) p J) ≤
      ((ℓ:ℝ)^2/n)^(J.card-1) := by
  induction ha with
  | root i h =>
    have hc := panel_pos m hn
    have ht : (fun z : Panel n m ℓ => Links (formula z) p {i}) = (fun _ => True) := by
      ext; simp [Links,h]
    rw [ht,← avg_ind]
    simp only [ind_true trivial,avg_const hc,card_singleton,Nat.sub_self,pow_zero,le_refl]
  | @step A a u hu hp ih =>
    have hne : u ≠ p u := by intro he; exact hu (he.symm ▸ hp)
    have hn' := panel_pos m hn
    let f (z : Panel n m ℓ) := ind (Links (formula z) p (insert u A))
    let g (z : Panel n m ℓ) := ind (Links (formula z) p A)
    let t (x y : Panel n m ℓ) := ¬Disjoint (formula y u).vars (formula x (p u)).vars
    have h (x y : Panel n m ℓ) : f (mix {u} x y) = g x * ind (t x y) := by
      have ee (i) (hi : i ∈ A) : formula (mix {u} x y) i = formula x i := by
        simp [formula,mix,show i ≠ u by rintro rfl; contradiction]
      have eq : Links (formula (mix {u} x y)) p A ↔ Links (formula x) p A := by
        unfold Links
        apply forall_congr'
        intro i
        apply forall_congr'
        intro hi
        rw [ee i hi,ee _ (a.closed _ hi)]
      unfold f g
      rw [← ind_and]
      apply congrArg ind
      rw [← eq]
      unfold Links t
      rw [forall_mem_insert,ee _ hp,show formula (mix {u} x y) u = formula y u by simp [formula,mix]]
      simp only [hne,false_or,and_comm]
    rw [← avg_ind]
    change avg f ≤ _
    rw [← avg_refresh (draw_pos hn) {u} f]
    have hstep (x : Panel n m ℓ) : avg (fun y => f (mix {u} x y)) ≤ g x * ((ℓ:ℝ)^2/n) := by
      simp_rw [h]
      rw [avg_mul,avg_ind]
      exact mul_le_mul_of_nonneg_left (parent_hit hn u (x (p u))) (ind_nn _)
    refine (avg_le hstep).trans ?_
    have he : avg (fun x => g x * ((ℓ:ℝ)^2/n)) = avg g * ((ℓ:ℝ)^2/n) := by
      unfold avg
      rw [← sum_mul]
      ring
    rw [he]
    unfold g
    rw [avg_ind,card_insert_of_notMem hu]
    have hpos := card_pos.mpr a.nonempty
    exact (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ (ℓ:ℝ)^2/n)).trans_eq
      (by rw [← pow_succ,show A.card-1+1 = A.card+1-1 by omega])

/-- We can afford all j^j parent maps since the factor j^(-j) in the
binomial estimate cancels it. No enumeration of labelled trees is needed. -/
theorem joined_bound (hn : ℓ ≤ n) (J : Blocks m) :
    chance (fun z : Panel n m ℓ => Joined (formula z) J) ≤
      (J.card:ℝ)^J.card * ((ℓ:ℝ)^2/n)^(J.card-1) := by
  let liftP (q : ↥J → ↥J) (u : Fin m) : Fin m := if h : u ∈ J then (q ⟨u,h⟩).val else u
  let E (q : ↥J → ↥J) (z : Panel n m ℓ) := Arbor (liftP q) J ∧ Links (formula z) (liftP q) J
  have he (z : Panel n m ℓ) (h : Joined (formula z) J) : ∃ q ∈ univ, E q z := by
    obtain ⟨p,ha,hf⟩ := joined_parent h
    let q : ↥J → ↥J := fun u => ⟨p u.val,ha.closed _ u.property⟩
    have hq (i) (hi : i ∈ J) : liftP q i = p i := by simp [q,liftP,hi]
    refine ⟨q,mem_univ _,ha.congr hq,fun i hi => ?_⟩
    rw [hq i hi]
    exact hf i hi
  refine (chance_le he).trans ((chance_union univ E).trans ?_)
  refine (sum_le_sum (g := fun _ => ((ℓ:ℝ)^2/n)^(J.card-1)) ?_).trans_eq (by simp)
  intro q _
  by_cases ha : Arbor (liftP q) J
  · exact (chance_le fun z (hz : E q z) => hz.2).trans (links_bound hn ha)
  · simp [chance,E,ha]
    positivity

end SemanticD4Core.D4
end
end

