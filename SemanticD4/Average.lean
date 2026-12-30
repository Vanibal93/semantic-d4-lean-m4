module

public import SemanticD4.Limit
public import SemanticD4.Witness

@[expose] public section
noncomputable section
open Finset Module Submodule
namespace SemanticD4Core.D4

variable {n : ℕ}

open scoped Classical
variable {Ω ι : Type} [Fintype Ω] {m : ℕ}

def avg (f : Ω → ℝ) := (∑ z, f z) * (Fintype.card Ω : ℝ)⁻¹
def ind (P : Prop) : ℝ := if P then 1 else 0
lemma ind_nn (P) : 0 ≤ ind P := by unfold ind; split <;> norm_num
lemma ind_le (P) : ind P ≤ 1 := by unfold ind; split <;> norm_num
lemma ind_true {P} (h : P) : ind P = 1 := by simp [ind,h]
lemma ind_false {P} (h : ¬ P) : ind P = 0 := by simp [ind,h]
lemma ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hp : P <;> simp [ind,hp]

lemma avg_ind (P : Ω → Prop) : avg (fun z => ind (P z)) = chance P := by
  rw [chance_sum P,div_eq_mul_inv]
  rfl

lemma avg_le {f g : Ω → ℝ} (h : ∀ z, f z ≤ g z) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_right (sum_le_sum fun z _ => h z) (by positivity)

lemma avg_add (f g : Ω → ℝ) :
    avg (fun z => f z + g z) = avg f + avg g := by simp [avg,sum_add_distrib,add_mul]
lemma avg_sub (f g : Ω → ℝ) :
    avg (fun z => f z - g z) = avg f - avg g := by simp [avg,sum_sub_distrib,sub_mul]
lemma avg_const (h : 0 < Fintype.card Ω) (c : ℝ) : avg (fun _ : Ω => c) = c := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  field_simp
lemma avg_mul (c : ℝ) (f : Ω → ℝ) :
    avg (fun z => c * f z) = c * avg f := by simp [avg, ← mul_sum,mul_assoc]

lemma avg_sum (s : Finset ι) (f : ι → Ω → ℝ) :
    avg (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [sum_comm,← sum_mul]

theorem finite_markov (f : Ω → ℝ) (hf : ∀ z, 0 ≤ f z) {t : ℝ} (ht : 0 < t) :
    chance (fun z => t < f z) ≤ avg f / t := by
  rw [le_div_iff₀ ht,mul_comm, ← avg_ind,← avg_mul]
  apply avg_le
  intro z
  by_cases h : t < f z
  · rw [ind_true h,mul_one]; exact h.le
  · rw [ind_false h,mul_zero]; exact hf _

def mix (U : Blocks m) (x y : Fin m → Ω) : Fin m → Ω := fun u => if u ∈ U then y u else x u
def mixEquiv (U : Blocks m) :
    ((Fin m → Ω) × (Fin m → Ω)) ≃ ((Fin m → Ω) × (Fin m → Ω)) :=
  let e := fun z : (Fin m → Ω) × (Fin m → Ω) => (mix U z.1 z.2, mix U z.2 z.1)
  have h : Function.Involutive e := by
    rintro ⟨x,y⟩
    ext u <;> by_cases hu : u ∈ U <;> simp [e,mix,hu]
  ⟨e,e,h,h⟩

/-- Swap a fixed set of independent coordinates between two samples. -/
theorem avg_refresh (h : 0 < Fintype.card Ω) (U : Blocks m)
    (f : (Fin m → Ω) → ℝ) :
    avg (fun x => avg (fun y => f (mix U x y))) = avg f := by
  have he := (mixEquiv (Ω := Ω) U).sum_comp (fun z => f z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  change (∑ x, ∑ y, f (mix U x y)) = ∑ x, ∑ _ : Fin m → Ω, f x at he
  have hh : 0 < Fintype.card (Fin m → Ω) := by rw [Fintype.card_fun]; positivity
  unfold avg
  rw [← sum_mul,he]
  simp only [sum_const,nsmul_eq_mul,card_univ,← mul_sum]
  field_simp

def Reads (U : Blocks m) (f : (Fin m → Ω) → ℝ) :=
  ∀ x y, (∀ i ∈ U, x i = y i) → f x = f y

theorem avg_independent (h : 0 < Fintype.card Ω) {U V : Blocks m}
    {f g : (Fin m → Ω) → ℝ} (hf : Reads U f) (hg : Reads V g) (hd : Disjoint U V) :
    avg (fun x => f x * g x) = avg f * avg g := by
  rw [← avg_refresh h V (fun x => f x * g x)]
  have h1 (x y) : f (mix V x y) = f x := hf _ _ fun i hi =>
    by simp [mix,disjoint_left.mp hd hi]
  have h2 (x y) : g (mix V x y) = g y := hg _ _ fun i hi => by simp [mix,hi]
  simp_rw [h1,h2,avg_mul]
  unfold avg
  rw [← sum_mul]
  ring

end SemanticD4Core.D4
end
end

