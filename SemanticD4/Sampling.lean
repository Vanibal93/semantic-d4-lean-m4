module

public import SemanticD4.Expansion
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

open scoped Classical
variable {m ℓ : ℕ} {Ω : Type} [Fintype Ω]

/-- Uniform probability on a finite nonempty space. Off-range sizes with
no clauses available use Lean's 0/0 convention, never used in the estimates. -/
def chance (P : Ω → Prop) : ℝ :=
  ((univ.filter P).card:ℝ) / Fintype.card Ω

lemma chance_nn (P : Ω → Prop) : 0 ≤ chance P := by unfold chance; positivity

lemma chance_le {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : chance P ≤ chance Q := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (monotone_filter_right _ (fun a _ => h a))

lemma chance_eq (P : Ω → Prop) [DecidablePred P] :
    chance P = ((univ.filter P).card:ℝ) / Fintype.card Ω := by
  unfold chance
  congr 3
  ext; simp

lemma chance_not (P : Ω → Prop) (h : 0 < Fintype.card Ω) :
    chance (fun ω => ¬P ω) = 1 - chance P := by
  have he := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ] at he
  rw [chance_eq (fun ω => ¬ P ω),chance_eq P]
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, ← Nat.cast_add, he, div_self (by positivity)]

lemma chance_union {ι : Type} (s : Finset ι) (P : ι → Ω → Prop) :
    chance (fun ω => ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, chance (P i) := by
  rw [chance_eq (fun ω => ∃ i ∈ s, P i ω)]
  unfold chance
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have he : (univ.filter fun ω => ∃ i ∈ s, P i ω) = s.biUnion fun i => univ.filter (P i) := by
    ext; simp
  rw [he]
  exact_mod_cast card_biUnion_le

lemma chance_or (P Q : Ω → Prop) :
    chance (fun ω => P ω ∨ Q ω) ≤ chance P + chance Q := by
  rw [chance_eq (fun ω => P ω ∨ Q ω),chance_eq P,chance_eq Q]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have he : (univ.filter fun ω => P ω ∨ Q ω) = univ.filter P ∪ univ.filter Q := by ext; simp
  rw [he]
  exact_mod_cast card_union_le _ _

theorem iid_all (P : Fin m → Ω → Prop) :
    chance (fun f : Fin m → Ω => ∀ i, P i (f i)) = ∏ i, chance (P i) := by
  let e : {f : Fin m → Ω // ∀ i, P i (f i)} ≃ ((i : Fin m) → {a // P i a}) :=
    ⟨fun f i => ⟨f.val i, f.property i⟩, fun x => ⟨fun i => (x i).val,fun i => (x i).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have h := Fintype.card_congr e
  rw [Fintype.card_pi] at h
  simp only [Fintype.card_subtype] at h
  rw [chance_eq (fun f : Fin m → Ω => ∀ i, P i (f i))]
  unfold chance
  rw [h, Nat.cast_prod,prod_div_distrib,Fintype.card_fun,Nat.cast_pow,prod_const,card_univ]

theorem iid_on (J : Blocks m) (P : Ω → Prop) (h : 0 < Fintype.card Ω) :
    chance (fun f : Fin m → Ω => ∀ i ∈ J, P (f i)) = (chance P)^J.card := by
  let Q (i : Fin m) (ω : Ω) := i ∈ J → P ω
  have hi (i : Fin m) : chance (Q i) = if i ∈ J then chance P else 1 := by
    by_cases hi : i ∈ J
    · simp [Q,hi]
    · simp [Q,hi,chance,div_self (show (Fintype.card Ω:ℝ) ≠ 0 by positivity)]
  change chance (fun f : Fin m → Ω => ∀ i, Q i (f i)) = _
  rw [iid_all]
  simp_rw [hi]
  rw [prod_ite_mem,univ_inter,prod_const]

/-- Exactly ℓ distinct variables, with one independent sign per variable.
Sampling a function from Fin m is sampling with replacement. -/
abbrev Scope (n ℓ : ℕ) := ↥(powersetCard ℓ (univ : Vars n))
abbrev Draw (n ℓ : ℕ) := Σ V : Scope n ℓ, (↥V.val → Bool)
abbrev Panel (n m ℓ : ℕ) := Fin m → Draw n ℓ

def clauseOf (z : Draw n ℓ) : Clause n :=
  ⟨z.1.val, fun i => if hi : i ∈ z.1.val then z.2 ⟨i,hi⟩ else false, false⟩
def formula (z : Panel n m ℓ) : CNF n m := fun u => clauseOf (z u)

lemma scope_card (V : Scope n ℓ) : V.val.card = ℓ := (mem_powersetCard.mp V.property).2

lemma uniform_width (z : Panel n m ℓ) (i : Fin m) : (formula z i).vars.card = ℓ :=
  scope_card (z i).1

lemma draw_card (n ℓ : ℕ) : Fintype.card (Draw n ℓ) = n.choose ℓ * 2^ℓ := by
  unfold Draw
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,scope_card,
    sum_const,card_univ,smul_eq_mul,Scope,card_powersetCard,Fintype.card_fin]

lemma draw_pos (hn : ℓ ≤ n) : 0 < Fintype.card (Draw n ℓ) := by
  rw [draw_card]
  exact Nat.mul_pos (Nat.choose_pos hn) (by positivity)

lemma panel_pos (m : ℕ) (hn : ℓ ≤ n) : 0 < Fintype.card (Panel n m ℓ) := by
  rw [Fintype.card_fun]
  exact pow_pos (draw_pos hn) _

lemma chance_sum (P : Ω → Prop) [DecidablePred P] :
    chance P = (∑ a : Ω, if P a then (1:ℝ) else 0) / Fintype.card Ω := by
  rw [chance_eq P,sum_boole]

lemma fail_iff (V : Scope n ℓ) (b : ↥V.val → Bool) (x : Cube n) :
    falsity (clauseOf (n := n) (ℓ := ℓ) ⟨V,b⟩) x ≠ 0 ↔ b = (fun i => !x i.val) := by
  rw [Ne,falsity_zero_iff]
  constructor
  · intro h
    funext i
    have hn : x i.val ≠ b i := fun he => h (.inr
      ⟨i.val,i.property,by simp [clauseOf,i.property,he]⟩)
    cases h1 : x i.val <;> cases h2 : b i <;> simp_all
  · rintro rfl (h|⟨i,hi,h⟩)
    · cases h
    change i ∈ V.val at hi
    simp [clauseOf,hi] at h

def satFactor (ℓ : ℕ) : ℝ := 1-1/2^ℓ

theorem single_sat (x : Cube n) (hn : ℓ ≤ n) :
    chance (fun z : Draw n ℓ => falsity (clauseOf z) x = 0) = satFactor ℓ := by
  have fail : chance (fun z : Draw n ℓ => falsity (clauseOf z) x ≠ 0) = 1/2^ℓ := by
    rw [chance_sum,draw_card,Fintype.sum_sigma]
    simp only [fail_iff]
    have h (V : Scope n ℓ) :
        (∑ b : ↥V.val → Bool, if b = (fun i => !x i.val) then (1:ℝ) else 0) = 1 := by simp
    simp only [h,sum_const,card_univ,Scope,Fintype.card_coe,card_powersetCard,Fintype.card_fin,
      nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have h1 : 0 < n.choose ℓ := Nat.choose_pos hn
    field_simp
  have hh := chance_not (fun z : Draw n ℓ => falsity (clauseOf z) x = 0) (draw_pos hn)
  unfold satFactor
  rw [← fail,hh]
  ring

/-- The CNF is unsatisfiable as a conjunction of M3 falsity equations. -/
def Unsat (F : CNF n m) := ¬∃ x : Cube n, ∀ i, falsity (F i) x = 0

theorem first_moment_unsat (m : ℕ) (hn : ℓ ≤ n) :
    chance (fun z : Panel n m ℓ => ¬ Unsat (formula z)) ≤ 2^n * satFactor ℓ ^ m := by
  let P := fun (x : Cube n) (z : Panel n m ℓ) => ∀ i, falsity (formula z i) x = 0
  refine le_trans (chance_le ?_) ((chance_union univ P).trans ?_)
  · intro z h
    obtain ⟨x,hx⟩ := not_not.mp h
    exact ⟨x,mem_univ _,hx⟩
  · have hh (x : Cube n) : chance (P x) = satFactor ℓ ^ m := by
      unfold P formula Panel
      rw [iid_all (fun _ : Fin m => fun z : Draw n ℓ => falsity (clauseOf z) x = 0)]
      simp [single_sat x hn]
    simp [hh,Cube]

theorem single_inside (S : Vars n) (ℓ : ℕ) :
    chance (fun z : Draw n ℓ => (clauseOf z).vars ⊆ S) =
    (S.card.choose ℓ:ℝ) / n.choose ℓ := by
  rw [chance_sum,draw_card,Fintype.sum_sigma]
  have hh : ∀ V : Scope n ℓ,
      (∑ b : ↥V.val → Bool, if (clauseOf (n := n) (ℓ := ℓ) ⟨V,b⟩).vars ⊆ S then (1:ℝ) else 0)
      = if V.val ⊆ S then 2^ℓ else 0 := by
    intro V
    by_cases h : V.val ⊆ S <;> simp [clauseOf,h,scope_card]
  simp_rw [hh]
  have h1 : (∑ V : Scope n ℓ, if V.val ⊆ S then (2:ℝ)^ℓ else 0) =
      ∑ V ∈ powersetCard ℓ S, (2:ℝ)^ℓ := by
    rw [← sum_subtype (powersetCard ℓ (univ : Vars n)) (fun _ => Iff.rfl)
      (fun V => if V ⊆ S then (2:ℝ)^ℓ else 0), ← sum_filter]
    rw [show (powersetCard ℓ (univ : Vars n)).filter (· ⊆ S) = powersetCard ℓ S by
      ext; simp [and_comm]]
  rw [h1,sum_const,card_powersetCard,nsmul_eq_mul]
  push_cast
  exact mul_div_mul_right _ _ (by positivity)

theorem choose_ratio_le {v : ℕ} (hv : v ≤ n) (hn : ℓ ≤ n) :
    (v.choose ℓ:ℝ) / n.choose ℓ ≤ ((v:ℝ)/n)^ℓ := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    by_cases h : v ≤ k
    · rw [Nat.choose_eq_zero_of_lt (by omega : v < k+1),Nat.cast_zero,zero_div]
      positivity
    have h1 : 0 < n.choose k := Nat.choose_pos (by omega)
    have h2 : 0 < n.choose (k+1) := Nat.choose_pos hn
    have h3 : (0:ℝ) < n-k := by exact sub_pos.mpr (by exact_mod_cast hn)
    have h4 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h5 : (0:ℝ) ≤ v-k := sub_nonneg.mpr (by exact_mod_cast (by omega : k ≤ v))
    have aux (a : ℕ) (ha : k ≤ a) :
        (a.choose (k+1):ℝ)*(k+1) = (a.choose k:ℝ)*(a-k) := by
      have t := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq a k)
      simpa [Nat.cast_sub ha] using t
    have hu := aux v (by omega)
    have hn' := aux n (by omega)
    rw [pow_succ]
    calc
      _ = ((v.choose k:ℝ)/n.choose k)*((v-k)/(n-k)) := by
        rw [div_mul_div_comm,← hu,← hn',mul_div_mul_right _ _ (by positivity)]
      _ ≤ _ := by
        apply mul_le_mul (ih (by omega)) _ (div_nonneg h5 h3.le) (by positivity)
        rw [div_le_div_iff₀ h3 h4]
        nlinarith [mul_le_mul_of_nonneg_left (show (v:ℝ) ≤ n by exact_mod_cast hv)
          (Nat.cast_nonneg (α := ℝ) k)]

theorem fixed_inside (hn : ℓ ≤ n) (S : Vars n) (J : Blocks m) :
    chance (fun z : Panel n m ℓ => neighbors (formula z) J ⊆ S) ≤
    ((S.card:ℝ)/n)^(ℓ * J.card) := by
  have he : (fun z : Panel n m ℓ => neighbors (formula z) J ⊆ S) =
      (fun z : Panel n m ℓ => ∀ i ∈ J, (clauseOf (z i)).vars ⊆ S) := by
    funext z
    exact propext biUnion_subset_iff_forall_subset
  rw [he, iid_on J (fun y : Draw n ℓ => (clauseOf y).vars ⊆ S) (draw_pos hn),
    single_inside, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (choose_ratio_le (by simpa using card_le_univ S) hn) _

end SemanticD4Core.D4
end
end

