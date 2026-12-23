import Ninth

/- Independent interpretation of IX.ninth using normalized real probabilities.
   All four coordinates have finite range because the sample space is Fin n. -/
noncomputable section
namespace ShannonAudit
open Real Finset Ingleton.Slot
set_option maxHeartbeats 1000000

structure Source (n : ℕ) where
  p : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ p i
  normalized : ∑ i, p i = 1
  coord : Ingleton.Slot → Fin n → ℕ

variable {n : ℕ} (s : Source n)
abbrev Slots := List Ingleton.Slot
def obs (t : Slots) (i : Fin n) := t.map (fun a => s.coord a i)
def prob (t : Slots) (v : List ℕ) :=
  ∑ i, if obs s t i = v then s.p i else 0

-- Sum once per distinct output. Real.log 0 = 0 in Lean.
def H (t : Slots) := ∑ v ∈ univ.image (obs s t), -(prob s t v * log (prob s t v))

theorem expected (t : Slots) : H s t =
    ∑ i, -(s.p i * log (prob s t (obs s t i))) := by
  have e (v : List ℕ) : -(prob s t v * log (prob s t v)) =
      ∑ i, if obs s t i = v then -(s.p i * log (prob s t v)) else 0 := by
    generalize log (prob s t v) = a
    unfold prob
    rw [sum_mul, ← sum_neg_distrib]
    apply sum_congr rfl; intro i _
    by_cases h : obs s t i = v <;> simp [h]
  unfold H
  simp only [e]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  simp [mem_image_of_mem]

theorem bounds (t : Slots) : 0 ≤ H s t ∧ H s t ≤ H s [A,B,C,D] := by
  let u := [A,B,C,D]
  have ref (i j : Fin n) (e : obs s u j = obs s u i) : obs s t j = obs s t i := by
    simp [obs,u] at e
    have same (a : Ingleton.Slot) : s.coord a j = s.coord a i := by
      cases a
      · exact e.1
      · exact e.2.1
      · exact e.2.2.1
      · exact e.2.2.2
    unfold obs; rw [funext same]
  have top (i : Fin n) : prob s t (obs s t i) ≤ 1 := by
    rw [← s.normalized]
    apply sum_le_sum; intro j _
    split
    · exact le_rfl
    · exact s.nonneg _
  have bot (i : Fin n) : s.p i ≤ prob s u (obs s u i) := by
    simpa using single_le_sum (f := fun j => if obs s u j = obs s u i then s.p j else 0)
      (fun j _ => ite_nonneg (s.nonneg _) le_rfl) (mem_univ i)
  have mid (i : Fin n) : prob s u (obs s u i) ≤ prob s t (obs s t i) := by
    apply sum_le_sum; intro j _
    by_cases h : obs s u j = obs s u i
    · rw [if_pos h, if_pos (ref i j h)]
    · rw [if_neg h]; exact ite_nonneg (s.nonneg _) le_rfl
  rw [expected,expected]
  constructor
  · apply sum_nonneg; intro i _
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (s.nonneg _)
      (Real.log_nonpos ((s.nonneg i).trans ((bot i).trans (mid i))) (top i)))
  · apply sum_le_sum; intro i _
    rcases (s.nonneg i).eq_or_lt with z|h
    · simp [← z]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.log_le_log (h.trans_le (bot i)) (mid i)) h.le)

def Ing := (H s [A,C] + H s [B,C] - H s [C] - H s [A,B,C]) +
  (H s [A,D] + H s [B,D] - H s [D] - H s [A,B,D]) +
  (H s [C] + H s [D] - H s [C,D]) -
  (H s [A] + H s [B] - H s [A,B])
def scores : Set ℝ := {z | ∃ m : ℕ, ∃ q : Source m,
  0 < H q [A,B,C,D] ∧ z = -Ing q / H q [A,B,C,D]}
def M := sSup scores

theorem bounded : BddAbove scores := by
  refine ⟨5,?_⟩
  rintro z ⟨m,q,pos,rfl⟩
  apply (div_le_iff₀ pos).mpr
  unfold Ing
  linarith only [(bounds q [A]).2, (bounds q [B]).2, (bounds q [A,B,C]).2,
    (bounds q [A,B,D]).2, (bounds q [C,D]).2, (bounds q [A,B]).1,
    (bounds q [A,C]).1, (bounds q [A,D]).1, (bounds q [B,C]).1, (bounds q [B,D]).1]

open Ingleton
theorem asSum {α : Type} [AddCommMonoid α] (l : Law) (f : Atom → α) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def] using
    congrArg (fun k : Law => (k.map f).sum) (List.ofFn_get l).symm

variable (l : Law) (hl : 0 < total l)
def convertLaw (l : Law) (hl : 0 < total l) : Source l.length where
  p i := ((l.get i).weight : ℝ) / total l
  nonneg i := by positivity
  normalized := by
    rw [← sum_div, ← Nat.cast_sum, ← asSum l Atom.weight]
    exact div_self (Nat.cast_ne_zero.mpr hl.ne')
  coord a i := Ingleton.read (l.get i) a

theorem massSum (t : Slots) (x : Atom) : mass l t x =
    ∑ i, if t.map (Ingleton.read (l.get i)) = t.map (Ingleton.read x)
      then (l.get i).weight else 0 := by
  let f := fun y : Atom => if t.map (Ingleton.read y) = t.map (Ingleton.read x) then y.weight else 0
  refine Eq.trans ?_ (asSum l f)
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases e : t.map (Ingleton.read y) = t.map (Ingleton.read x)
    · simp [mass,total,f,e,-List.map_inj_left] at ih ⊢
      exact ih
    · have ne := Ne.symm e
      simp [mass,total,f,ne,e,-List.map_inj_left] at ih ⊢
      exact ih

theorem bridge (l : Law) (hl : 0 < total l) : H (convertLaw l hl) = entropy l := by
  funext t
  have hp : 0 < (total l : ℝ) := Nat.cast_pos.mpr hl
  let q := convertLaw l hl
  have e (i : Fin l.length) : prob q t (obs q t i) = (mass l t (l.get i) : ℝ) / total l := by
    rw [massSum,Nat.cast_sum,sum_div]
    unfold prob; apply sum_congr rfl; intro j _
    change (if t.map (Ingleton.read (l.get j)) = t.map (Ingleton.read (l.get i)) then
      ((l.get j).weight : ℝ) / total l else 0) = _
    split <;> simp
  have term (i : Fin l.length) :
      -(q.p i * log (prob q t (obs q t i))) =
      q.p i * log (total l) - (l.get i).weight * log (mass l t (l.get i)) / total l := by
    rw [e]
    have m : (l.get i).weight ≤ mass l t (l.get i) := by
      rw [massSum]
      simpa using single_le_sum (f := fun j => if t.map (Ingleton.read (l.get j)) =
        t.map (Ingleton.read (l.get i)) then (l.get j).weight else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    by_cases h : mass l t (l.get i) = 0
    · have w : (l.get i).weight = 0 := Nat.eq_zero_of_le_zero (h ▸ m)
      simp only [q,convertLaw,w,Nat.cast_zero,zero_div,zero_mul,sub_zero,neg_zero]
    rw [Real.log_div (Nat.cast_ne_zero.mpr h) hp.ne']
    dsimp [q,convertLaw]; ring
  change H q t = _
  rw [expected]; simp only [term,sum_sub_distrib,← sum_mul,q.normalized,one_mul,← sum_div]
  unfold entropy terms
  rw [List.map_map,asSum]; rfl

theorem strict : (1:ℝ)/9 < M := by
  obtain ⟨p,ht,hj,hv⟩ := IX.ninth
  let q := convertLaw p ht
  have j : 0 < H q [A,B,C,D] := by rw [show H q = entropy p from bridge p ht]; exact hj
  have e : -Ing q = violation (entropy p) := by
    unfold Ing
    rw [show H q = entropy p from bridge p ht]
    unfold violation mi cmi; ring
  have v : (1:ℝ)/9 < -Ing q / H q [A,B,C,D] := by
    rw [e,show H q = entropy p from bridge p ht]; exact hv
  exact v.trans_le (le_csSup bounded ⟨_,q,j,rfl⟩)
end ShannonAudit
#print axioms ShannonAudit.bridge
#print axioms ShannonAudit.strict
