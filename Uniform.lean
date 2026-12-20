import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace IX
open Real Finset
open scoped Classical

def size (A : Type) [Fintype A] : ℝ := Fintype.card A
variable {A B C D E : Type} [Fintype A] [Fintype B]
theorem spos (A : Type) [Fintype A] [Nonempty A] : 0 < size A := by
  unfold size
  exact Nat.cast_pos.mpr Fintype.card_pos
theorem sprod (A B : Type) [Fintype A] [Fintype B] :
    size (A × B) = size A * size B := by simp [size]
def av (f : A → ℝ) := (∑ i, f i) / size A
theorem av_const [Nonempty A] (c : ℝ) : (av fun _ : A => c) = c := by
  simp only [av, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (spos A).ne'
theorem av_add (f g : A → ℝ) : (av fun i => f i + g i) = av f + av g := by
  simp only [av, sum_add_distrib, add_div]
theorem av_sub (f g : A → ℝ) : (av fun i => f i - g i) = av f - av g := by
  simp only [av, sum_sub_distrib, sub_div]
theorem av_mul (c : ℝ) (f : A → ℝ) : (av fun i => c * f i) = c * av f := by
  simp only [av, ← mul_sum, mul_div_assoc]
theorem av_comm (f : A → B → ℝ) :
    (av fun i => av (f i)) = av fun j => av fun i => f i j := by
  simp only [av, ← sum_div]
  rw [sum_comm]; ring
theorem av_mono {f g : A → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)
theorem av_eq {f g : A → ℝ} (h : ∀ i, f i = g i) : av f = av g := congrArg av (funext h)
theorem av_prod (f : A × B → ℝ) : av f = av fun i => av fun j => f (i,j) := by
  simp only [av, Fintype.sum_prod_type, sprod, ← sum_div]; ring
theorem av_fst [Nonempty B] (f : A → ℝ) :
    (av fun i : A × B => f i.1) = av f := by rw [av_prod]; simp only [av_const]
theorem av_snd [Nonempty A] (f : B → ℝ) :
    (av fun i : A × B => f i.2) = av f := by rw [av_prod]; exact av_const (av f)
theorem av_le [Nonempty A] {f : A → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : av f ≤ c :=
  (av_mono (g := fun _ => c) h).trans_eq (av_const _)
theorem find_av [Nonempty A] (f : A → ℝ) : ∃ i, f i ≤ av f := by
  have h : ∑ i, f i ≤ ∑ _ : A, av f := by
    simp only [sum_const, card_univ, nsmul_eq_mul, av]
    exact le_of_eq (mul_div_cancel₀ _ (spos A).ne').symm
  obtain ⟨i,_,e⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨i,e⟩
def cnt (f : A → C) (x : A) : ℝ := ∑ y, if f y = f x then (1:ℝ) else 0
theorem cp (f : A → C) (x : A) : 0 < cnt f x := by
  apply lt_of_lt_of_le zero_lt_one
  unfold cnt
  simpa using single_le_sum (f := fun y => if f y = f x then (1:ℝ) else 0)
    (fun y _ => ite_nonneg zero_le_one le_rfl) (mem_univ x)
theorem ce {f : A → C} {x y : A} (h : f x = f y) : cnt f x = cnt f y := by
  unfold cnt; rw [h]
theorem cnt_mono {f : A → C} {g : A → D} (h : ∀ i j, f i = f j → g i = g j)
    (x : A) : cnt f x ≤ cnt g x := by
  apply sum_le_sum
  intro y _
  split_ifs with h1 h2 h3 <;> first | exact le_rfl | exact zero_le_one | exact (h2 (h _ _ h1)).elim

def pair (f : A → C) (g : A → D) (i : A) := (f i, g i)
def info (f : A → C) (x : A) := log (size A) - log (cnt f x)
def H (f : A → C) := av (info f)

theorem hm {f : A → C} {g : A → D} (h : ∀ i j, f i = f j → g i = g j) :
    H g ≤ H f :=
  av_mono fun x => sub_le_sub_left (Real.log_le_log (cp _ _) (cnt_mono h x)) _
theorem heq {f : A → C} {g : A → D} (h : ∀ i j, f i = f j ↔ g i = g j) :
    H f = H g := le_antisymm (hm fun i j => (h i j).mpr) (hm fun i j => (h i j).mp)

-- Averaging within the fibres of f preserves a sum.
theorem swap_fiber (f : A → C) (w : A → ℝ) :
    ∑ i, (∑ j, if f j = f i then w j else 0) / cnt f i = ∑ i, w i := by
  simp only [sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ i, (if f i = f j then (1:ℝ) else 0) * (w j / cnt f j) := by
      apply sum_congr rfl
      intro i _
      by_cases e : f i = f j
      · simp [e, ce (f := f) e]
      · simp [e, Ne.symm e]
    _ = _ := by rw [← sum_mul]; exact mul_div_cancel₀ _ (cp f j).ne'

theorem log_avg [Nonempty A] (u : A → ℝ) (p : ∀ i, 0 < u i)
    (h : ∑ i, u i ≤ size A) : av (fun i => log (u i)) ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (spos A).le
  have hh := sum_le_sum (s := univ) (fun i _ => Real.log_le_sub_one_of_pos (p i))
  rw [sum_sub_distrib] at hh
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
  exact hh.trans (sub_nonpos.mpr h)

theorem inside (f : A → C) (g : A → D) (k : A → E)
    (hf : ∀ i j, f i = f j → k i = k j)
    (hg : ∀ i j, g i = g j → k i = k j) (j : A) :
    ∑ i, (if f i = f j then cnt g i else 0) / cnt (pair f g) i ≤ cnt k j := by
  unfold cnt
  have it (p : Prop) [Decidable p] (v : A → ℝ) :
      (if p then ∑ y, v y else 0) = ∑ y, if p then v y else 0 := by by_cases h : p <;> simp [h]
  simp only [it, sum_div]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  by_cases e : ∃ z, f z = f j ∧ g y = g z
  · obtain ⟨z,hz,hy⟩ := e
    rw [if_pos ((hg _ _ hy).trans (hf _ _ hz))]
    let t := pair f g
    apply le_of_eq
    calc
      _ = ∑ i, (if t i = t z then (1:ℝ) else 0) / cnt t z := by
        apply sum_congr rfl
        intro i _
        by_cases h : t i = t z
        · have he : f i = f z ∧ g i = g z := Prod.mk.inj h
          rw [if_pos h, if_pos (he.1.trans hz), if_pos (hy.trans he.2.symm)]
          exact congrArg (fun a : ℝ => 1/a) (ce (f := t) h)
        · rw [if_neg h]
          by_cases a : f i = f j
          · have b : g y ≠ g i := fun b => h (Prod.ext (a.trans hz.symm) (b.symm.trans hy))
            rw [if_pos a, if_neg b, zero_div, zero_div]
          · rw [if_neg a, zero_div, zero_div]
      _ = 1 := by rw [← sum_div]; convert div_self (cp t z).ne' using 2; unfold cnt; congr; funext i; split <;> simp_all only [if_pos, if_neg]
  · have hz (i : A) : (if f i = f j then (if g y = g i then (1:ℝ) else 0) else 0) = 0 := by
      split_ifs with a b
      · exact (e ⟨i,a,b⟩).elim
      all_goals rfl
    simp only [hz, zero_div, sum_const_zero]
    exact ite_nonneg zero_le_one le_rfl

theorem submod [Nonempty A] (f : A → C) (g : A → D) (k : A → E)
    (hf : ∀ i j, f i = f j → k i = k j) (hg : ∀ i j, g i = g j → k i = k j) :
    H (pair f g) + H k ≤ H f + H g := by
  let u := fun i => cnt f i * cnt g i / cnt (pair f g) i / cnt k i
  have su : ∑ i, u i ≤ size A := by
    calc
      _ = ∑ i, ∑ j, (if f i = f j then cnt g i else 0) / cnt (pair f g) i / cnt k j := by
        apply sum_congr rfl
        intro i _
        simp only [u]
        rw [show cnt f i = ∑ j, if f j = f i then (1:ℝ) else 0 from rfl,
          sum_mul, sum_div, sum_div]
        apply sum_congr rfl
        intro j _
        by_cases e : f i = f j
        · rw [if_pos e.symm, if_pos e, one_mul, ce (f := k) (hf _ _ e)]
        · simp [e,Ne.symm e]
      _ ≤ ∑ _ : A, (1:ℝ) := by
        rw [sum_comm]
        apply sum_le_sum
        intro j _
        rw [← sum_div]
        exact (div_le_iff₀ (cp k j)).mpr (by rw [one_mul]; exact inside f g k hf hg j)
      _ = size A := by simp [size]
  have l := log_avg u (fun i => div_pos (div_pos (mul_pos (cp _ _) (cp _ _)) (cp _ _)) (cp _ _)) su
  have e : (av fun i => log (u i)) = H (pair f g) + H k - (H f + H g) := by
    unfold H
    rw [← av_add, ← av_add, ← av_sub]
    apply av_eq
    intro i
    have a := cp f i
    have b := cp g i
    have c := cp (pair f g) i
    have d := cp k i
    dsimp only [u,info]
    rw [Real.log_div (by positivity) d.ne',Real.log_div (by positivity) c.ne',
      Real.log_mul a.ne' b.ne']
    ring
  exact sub_nonpos.mp (e ▸ l)

theorem cap [Nonempty A] [Nonempty B] (f : A → B) : H f ≤ log (size B) := by
  have hs : ∑ i, 1 / cnt f i ≤ size B := by
    rw [← Fintype.sum_fiberwise f]
    have h (b : B) : (∑ i : {i // f i = b}, 1 / cnt f i.val) ≤ 1 := by
      let n := ∑ i, if f i = b then (1:ℝ) else 0
      have e (i : {i // f i = b}) : cnt f i.val = n := by unfold cnt; rw [i.property]
      simp only [e, sum_const, nsmul_eq_mul, card_univ]
      rw [Fintype.card_subtype, Finset.card_filter]
      push_cast
      change n * (1/n) ≤ 1
      by_cases hz : n = 0
      · simp [hz]
      · exact le_of_eq (mul_div_cancel₀ _ hz)
    simpa [size] using sum_le_sum (s := univ) (fun b _ => h b)
  have a := spos A
  have b := spos B
  let u := fun i => size A * (1 / cnt f i) / size B
  have h := log_avg u (fun i => div_pos (mul_pos a (one_div_pos.mpr (cp _ _))) b) (by
    dsimp only [u]; rw [← sum_div, ← mul_sum]
    exact (div_le_iff₀ b).mpr (mul_le_mul_of_nonneg_left hs a.le))
  apply sub_nonpos.mp
  rw [show H f - log (size B) = av (fun i => log (u i)) by
    unfold H
    rw [← av_const (A := A) (log (size B)), ← av_sub]
    apply av_eq
    intro i
    have t := cp f i
    dsimp only [u,info]
    rw [Real.log_div (by positivity) b.ne', Real.log_mul a.ne' (by positivity),
        Real.log_div one_ne_zero t.ne', Real.log_one]
    ring]
  exact h

theorem join_le [Nonempty A] (f : A → C) (g : A → D) : H (pair f g) ≤ H f + H g := by
  have u : H (fun _ : A => ()) = 0 := by
    have e (i : A) : cnt (fun _ : A => ()) i = size A := by simp [cnt,size]
    unfold H; change (av fun i : A => log (size A) - log (cnt (fun _ : A => ()) i)) = 0; simp only [e,sub_self,av_const]
  simpa only [u,add_zero] using submod f g (fun _ => ()) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
end IX
