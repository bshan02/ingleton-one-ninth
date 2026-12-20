import Uniform
import Ingleton
noncomputable section
namespace IX
open Real Finset
open scoped Classical
set_option maxHeartbeats 1000000

open Ingleton Slot
variable {T G K : Type} [Fintype T] [Nonempty T] [Fintype G] [AddCommGroup G]
theorem toLaw (a : T → Atom) (w : ∀ i, (a i).weight = 1) :
    ∃ p : Law, 0 < total p ∧ entropy p = fun s => H (fun i => s.map (read (a i))) := by
  let p := univ.toList.map a
  have t : total p = Fintype.card T := by simp [total,p,List.map_map,Function.comp_def,w]
  refine ⟨p,t.symm ▸ Fintype.card_pos,?_⟩
  funext s
  let f := fun i => s.map (read (a i))
  have m (i : T) : (mass p s (a i) : ℝ) = cnt f i := by
    have e (l : List T) : total ((l.map a).filter fun y => s.map (read (a i)) == s.map (read y)) =
        (l.map fun j => if f j = f i then 1 else 0).sum := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        by_cases h : f j = f i
        · have b : (s.map (read (a i)) == s.map (read (a j))) = true := (beq_iff_eq _ _).mpr h.symm
          simp [b,h,total,w] at ih ⊢
          exact ih
        · have b : (s.map (read (a i)) == s.map (read (a j))) = false := by
            simp [show s.map (read (a i)) ≠ s.map (read (a j)) from Ne.symm h]
          simp [b,h,ih]
    unfold mass; dsimp only [p]
    rw [e, ← List.sum_toFinset _ (nodup_toList _), toList_toFinset]
    simp only [cnt,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply sum_congr rfl; intro j _; by_cases h : f j = f i <;> simp [h]
  unfold entropy
  rw [t]
  simp only [terms,p,List.map_map,Function.comp_def,w, Nat.cast_one,one_mul,
    ← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  change log (size T) - (∑ i, log (mass p s (a i))) / size T = H f
  simp only [m]
  exact (av_sub (fun _ : T => log (size T)) (fun i => log (cnt f i)) |>.trans
    (by rw [av_const]; rfl)).symm

def sh (x : T → G) (i : T × G) := i.2 + x i.1
theorem shifted (x : T → G) (f : T → K) :
    H (pair (sh x) (fun i => f i.1)) = log (size G) + H f := by
  have e (i : T × G) : cnt (pair (sh x) (fun i => f i.1)) i = cnt f i.1 := by
    unfold cnt
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    by_cases h : f j = f i.1
    · simp [pair,sh,h,← eq_sub_iff_add_eq]
    · simp [pair,h]
  change (av fun i => log (size (T × G)) - log (cnt (pair (sh x) (fun j => f j.1)) i)) = _
  simp only [e,sprod,Real.log_mul (spos T).ne' (spos G).ne']
  unfold H; rw [← av_fst (B := G) (info f), ← av_const (A := T × G) (log (size G)), ← av_add]
  apply av_eq; intro i; unfold info; rw [av_const]; ring

theorem singleton (x : T → G) : H (sh x) = log (size G) := by
  have e := shifted x (fun _ => ())
  have z : H (fun _ : T => ()) = 0 := by
    change (av fun i : T => log (size T) - log (cnt (fun _ : T => ()) i)) = 0
    simp [cnt,size,av_const]
  rw [z,add_zero] at e
  exact (heq (by intros; simp [pair])).trans e

theorem two (x y z : T → G) (h : ∀ i, y i = x i + z i) :
    H (pair (sh x) (sh y)) = log (size G) + H z := by
  refine Eq.trans (heq ?_) (shifted x z)
  intro i j
  simp only [pair, Prod.mk.injEq,sh,h,← add_assoc]
  by_cases e : i.2 + x i.1 = j.2 + x j.1 <;> simp [e]

omit [Nonempty T] in
theorem flipH {U V : Type} (x : T → U) (y : T → V) :
    H (pair x y) = H (pair y x) := heq (by intros; simp [pair,and_comm])

theorem realize (x y : T → G) (pos : 0 < log (size G))
    (h : log (size G) < 26 * H (x-y) - 9 * (2 * H x + 2 * H y + H (x+y))) :
    Beats (1/9) := by
  let a : T → G := 0
  let b := x+y
  let enc := fun g : G => (Fintype.equivFin G g).val
  have inj (u v : G) : enc u = enc v ↔ u = v :=
    (show Function.Injective enc from Fin.val_injective.comp (Fintype.equivFin G).injective).eq_iff
  let atom := fun i => Atom.mk 1 (enc (sh a i)) (enc (sh b i)) (enc (sh x i)) (enc (sh y i))
  obtain ⟨p,t,e⟩ := toLaw atom (fun i => rfl)
  have rel (i : T × G) : sh a i + sh b i = sh x i + sh y i := by
    simp only [sh,a,b, Pi.zero_apply,Pi.add_apply]; abel
  have same (i j : T × G) (u : sh a i = sh a j) (v : sh b i = sh b j) :
      sh x i = sh x j ↔ sh y i = sh y j := by
    have w := (rel i).symm.trans (by rw [u,v,rel j])
    constructor
    · intro k; rw [k] at w; exact add_left_cancel w
    · intro k; rw [k] at w; exact add_right_cancel w
  have full (i j : T × G) : sh a i = sh a j ∧ sh b i = sh b j ∧ sh x i = sh x j ∧ sh y i = sh y j ↔
      sh a i = sh a j ∧ sh b i = sh b j ∧ sh x i = sh x j :=
    ⟨fun ⟨u,v,w,_⟩ => ⟨u,v,w⟩,fun ⟨u,v,w⟩ => ⟨u,v,w,(same i j u v).mp w⟩⟩
  have f : entropy p [A,B,C,D] = entropy p [A,B,C] := by
    rw [e]; apply heq; intro i j; simpa [atom,Ingleton.read,inj] using full i j
  have g : entropy p [A,B,C] = entropy p [A,B,D] := by
    rw [e]; apply heq; intro i j; simp only [atom,Ingleton.read,List.map,List.cons.injEq,inj,and_true]
    exact ⟨fun ⟨u,v,w⟩ => ⟨u,v,(same i j u v).mp w⟩,fun ⟨u,v,w⟩ => ⟨u,v,(same i j u v).mpr w⟩⟩
  have j1 : entropy p [A] ≤ joint (entropy p) := by
    unfold joint; rw [e]; apply hm; intro i j; simp only [List.map,List.cons.injEq,and_true]; tauto
  have j2 : entropy p [C,D] ≤ joint (entropy p) := by
    unfold joint; rw [e]; apply hm; intro i j; simp only [List.map,List.cons.injEq,and_true]; tauto
  have hA : entropy p [A] = log (size G) := by
    rw [e]
    refine Eq.trans (heq ?_) (singleton a)
    intro i j; simp [atom,Ingleton.read,inj,pair,and_comm]
  have hB : entropy p [B] = log (size G) := by
    rw [e]
    refine Eq.trans (heq ?_) (singleton b)
    intro i j; simp [atom,Ingleton.read,inj,pair,and_comm]
  have hAB : entropy p [A,B] = log (size G) + H (x+y) := by
    rw [e]
    refine Eq.trans (heq ?_) (two a b (x+y) (by intro i; simp [a,b,add_comm]))
    intro i j; simp [atom,Ingleton.read,inj,pair,and_comm]
  have hAC : entropy p [A,C] = log (size G) + H x := by
    rw [e]
    refine Eq.trans (heq ?_) (two a x x (by intro i; simp [a,b,add_comm]))
    intro i j; simp [atom,Ingleton.read,inj,pair,and_comm]
  have hAD : entropy p [A,D] = log (size G) + H y := by
    rw [e]
    refine Eq.trans (heq ?_) (two a y y (by intro i; simp [a,b,add_comm]))
    intro i j; simp [atom,Ingleton.read,inj,pair,and_comm]
  have hCB : entropy p [B,C] = log (size G) + H y := by
    rw [e]
    refine Eq.trans (heq ?_) (two x b y (by intro i; simp [a,b,add_comm]))
    intro i j; simp [atom,Ingleton.read,inj,pair,and_comm]
  have hDB : entropy p [B,D] = log (size G) + H x := by
    rw [e]
    refine Eq.trans (heq ?_) (two y b x (by intro i; simp [a,b,add_comm]))
    intro i j; simp [atom,Ingleton.read,inj,pair,and_comm]
  have hDC : entropy p [C,D] = log (size G) + H (x-y) := by
    rw [e]
    refine Eq.trans (heq ?_) (two y x (x-y) (by intro i; simp [a,b,add_comm]))
    intro i j; simp [atom,Ingleton.read,inj,pair,and_comm]
  have jp := pos.trans_le (hA ▸ j1 : log (size G) ≤ joint (entropy p))
  refine ⟨p,t,jp,(lt_div_iff jp).mpr ?_⟩
  rw [expand]
  unfold joint at *
  linarith only [h,j2,f,g,hA,hB,hAB,hAC,hAD,hCB,hDB,hDC]

abbrev Fib (p : T → K) (i : T) := {j // p j = p i}
instance fibNonempty (p : T → K) (i : T) : Nonempty (Fib p i) := ⟨⟨i,rfl⟩⟩
def res {U : Type} (p : T → K) (i : T) (x : T → U) := fun j : Fib p i => x j.val

omit [Nonempty T] [Fintype G] [AddCommGroup G] in
theorem conditional (p : T → K) (x : T → G) :
    (av fun i => H (res p i x)) = H (pair p x) - H p := by
  unfold H
  rw [← av_sub]
  unfold av
  congr 1
  refine Eq.trans ?_ (swap_fiber p _)
  apply sum_congr rfl
  intro i _
  have sub (v : T → ℝ) : (∑ j : Fib p i, v j.val) = ∑ j, if p j = p i then v j else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (by simp) v).symm
  have sz : size (Fib p i) = cnt p i := by simpa [size,cnt] using sub (fun _ => 1)
  dsimp only
  rw [sz,← sub]
  congr 1
  apply sum_congr rfl
  intro j _
  have c : cnt (res p i x) j = cnt (pair p x) j.val := by
    refine Eq.trans (sub (fun a => if x a = x j.val then 1 else 0)) ?_
    unfold cnt; apply sum_congr rfl; intro a _
    simp [pair,j.property,ite_and]
  unfold info
  rw [sz,c,ce (f := p) j.property]; ring

theorem extractLaw (p : T → K) (x y : T → G) (pos : 0 < log (size G))
    (h : log (size G) < 26 * H (pair p (x-y)) + 19 * H p -
      9 * (2 * H (pair p x) + 2 * H (pair p y) + H (pair p (x+y)))) :
    Beats (1/9) := by
  by_contra bad
  have e := av_le (A := T) (c := log (size G)) (f := fun i =>
    26 * H (res p i (x-y)) - 9 * (2 * H (res p i x) + 2 * H (res p i y) + H (res p i (x+y))))
    (fun i => le_of_not_gt (fun he => bad (realize (res p i x) (res p i y) pos he)))
  simp only [av_sub,av_add,av_mul,conditional] at e
  linarith
end IX
