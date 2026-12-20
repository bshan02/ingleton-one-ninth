import Loss
noncomputable section
namespace IX
open Real Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {T G : Type} [Fintype T] [Nonempty T] [AddCommGroup G] [Fintype G]
def gap (x y : T → G) := 5 * H (x-y) + 20 * H (pair (x-y) x) -
  9 * (2 * H x + 2 * H y + H (x+y))

theorem reduce (s : Sep G) (x y : T → G) (d : H (pair (x-y) x) < 2 * H (x-y))
    (h : 65 * log 11 + 45 * (2 * log 2 + dev (pair (x-y) x) + 2 * dev (x-y)) < gap x y) :
    Ingleton.Beats (1/9) := by
  let w := x-y
  let j := H (pair w x)
  have r : 0 ≤ j - H w := sub_nonneg.mpr (hm (fun _ _ e => congrArg Prod.fst e))
  obtain ⟨k,a,b⟩ := roundRate r
  obtain ⟨l,c,e⟩ := roundRate (sub_pos.mpr d).le
  change j < 2 * H w at d
  change 2 * H w - j ≤ _ at c
  change _ ≤ 2 * H w - j + _ at e
  obtain ⟨m,n,good⟩ := chooseMaps s w x k l a (by linarith)
  let p := pair (m ∘ x) (m ∘ w)
  let z := pair p (n ∘ w)
  have sub := submod z w (pair (m ∘ w) (n ∘ w))
    (by intro i t q; exact congrArg (fun v => (v.1.2,v.2)) q)
    (by intro i t q; simp [pair,q])
  have ref : H (pair w (m ∘ x)) ≤ H (pair z w) :=
    hm (fun _ _ q => congrArg (fun v => (v.2,v.1.1.1)) q)
  have pp : H z ≤ H p + log (size (V l)) :=
    (join_le _ _).trans (add_le_add_left (cap _) _)
  have cost (f g : T → G) (q : ∀ i t, f i = f t → m (g i) = m (g t) → p i = p t) :
      H (pair p (n ∘ f)) ≤ H f + log (size (V k)) := by
    refine le_trans ?_ ((join_le f (m ∘ g)).trans (add_le_add_left (cap _) _))
    apply hm
    intro i t u
    obtain ⟨u,v⟩ := Prod.mk.inj u
    exact Prod.ext (q i t u v) (congrArg n u)
  have xx := cost x w (by intro i t u v; exact Prod.ext (congrArg m u) v)
  have yy := cost y w (by
    intro i t u v
    refine Prod.ext ?_ v
    change m (x i) = m (x t)
    simp only [w,Pi.sub_apply,map_sub,u,sub_left_inj] at v; exact v)
  have ss := cost (x+y) x (by
    intro i t u v
    refine Prod.ext v ?_
    have uu := congrArg m u
    simp only [Pi.add_apply,map_add,v,add_right_inj] at uu
    change m (w i) = m (w t)
    simp [w,v,uu])
  apply extractLaw p (n ∘ x) (n ∘ y) (by linarith)
  rw [show n ∘ x - n ∘ y = n ∘ w by funext i; simp [w],
      show n ∘ x + n ∘ y = n ∘ (x+y) by funext i; simp]
  unfold gap at h
  dsimp only [j,w,z] at *
  linarith only [good,sub,ref,pp,xx,yy,ss,b,e,h]

def disp {U : Type} (x : T → U) := av fun i => (info x i - H x)^2
def dbl {U : Type} (x : T → U) := fun i : T × T => (x i.1,x i.2)
omit [Nonempty T] in
theorem idbl {U : Type} (x : T → U) (i : T × T) :
    info (dbl x) i = info x i.1 + info x i.2 := by
  have e : cnt (dbl x) i = cnt x i.1 * cnt x i.2 := by
    unfold cnt; rw [Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl; intro j _
    rw [mul_sum]; apply sum_congr rfl; intro k _
    by_cases h : x j = x i.1 <;> simp [dbl,h]
  unfold info
  rw [e,sprod,Real.log_mul (cp _ _).ne' (cp _ _).ne']
  haveI : Nonempty T := ⟨i.1⟩
  rw [Real.log_mul (spos T).ne' (spos T).ne']; ring

theorem hdbl {U : Type} (x : T → U) : H (dbl x) = 2 * H x := by
  change (av fun i => info (dbl x) i) = _
  simp only [idbl,av_add,av_fst,av_snd,H,two_mul]

theorem vdbl {U : Type} (x : T → U) : disp (dbl x) = 2 * disp x := by
  let v := fun i => info x i - H x
  have z : av v = 0 := by dsimp [v]; rw [av_sub,av_const]; exact sub_self _
  have e (i : T × T) : (info (dbl x) i - H (dbl x))^2 =
      v i.1 ^ 2 + v i.2 ^ 2 + 2 * (v i.1 * v i.2) := by rw [idbl,hdbl]; dsimp [v]; ring
  have cross : (av fun i : T × T => v i.1 * v i.2) = 0 := by
    rw [av_prod]; simp only [av_mul,z,mul_zero,av_const]
  unfold disp
  simp only [e,av_add,av_mul,cross,mul_zero,add_zero]
  rw [av_fst (fun i => v i ^ 2),av_snd (fun i => v i ^ 2),two_mul]

theorem dev_bound {U : Type} (x : T → U) {b : ℝ} (p : 0 < b) :
    dev x ≤ b + (1/b) * disp x := by
  unfold dev disp
  rw [← av_mul,← av_const (A := T) b]
  rw [av_const]
  refine le_trans (av_mono (g := fun i => b + 1/b * (info x i - H x)^2) ?_) (by rw [av_add,av_const])
  intro i
  dsimp only
  generalize info x i - H x = v
  rw [one_div,inv_mul_eq_div,show b + v^2 / b = (b*b+v^2)/b by field_simp]
  rw [le_div_iff₀ p]
  nlinarith [sq_nonneg (|v| - b),sq_abs v]

omit [Fintype G] in
theorem sepD (s : Sep G) : Sep (G × G) := by
  intro z h
  by_cases u : z.1 = 0
  · obtain ⟨a,e⟩ := s z.2 (fun q => h (Prod.ext u q))
    exact ⟨a.comp (AddMonoidHom.snd G G),e⟩
  · obtain ⟨a,e⟩ := s z.1 u
    exact ⟨a.comp (AddMonoidHom.fst G G),e⟩

def margin (x y : T → G) (b : ℝ) :=
  gap x y - 45 * (disp (pair (x-y) x) + 2 * disp (x-y)) / b

theorem boost (s : Sep G) (x y : T → G) (d : H (pair (x-y) x) < 2 * H (x-y))
    (b : ℝ) (p : 0 < b) (k : ℕ)
    (h : 65 * log 11 + 45 * (2 * log 2 + 3*b) < 2^k * margin x y b) :
    Ingleton.Beats (1/9) := by
  induction k generalizing T G with
  | zero =>
    rw [pow_zero,one_mul,margin] at h
    apply reduce s x y d
    have u := dev_bound (pair (x-y) x) p
    have v := dev_bound (x-y) p
    simp only [div_eq_mul_inv] at h u v
    linarith
  | succ k ih =>
    have e : info (pair (dbl x - dbl y) (dbl x)) = info (dbl (pair (x-y) x)) := by
      funext i; unfold info cnt; congr 2
      apply sum_congr rfl; intro j _
      simp [pair,dbl,and_assoc,and_comm,and_left_comm]
    have hh : H (pair (dbl x - dbl y) (dbl x)) = 2 * H (pair (x-y) x) :=
      (congrArg av e).trans (hdbl _)
    have vv : disp (pair (dbl x - dbl y) (dbl x)) = 2 * disp (pair (x-y) x) := by
      refine Eq.trans ?_ (vdbl _); unfold disp H; rw [e]
    have m : margin (dbl x) (dbl y) b = 2 * margin x y b := by
      unfold margin gap
      rw [hh,vv,show dbl x - dbl y = dbl (x-y) from rfl,
        show dbl x + dbl y = dbl (x+y) from rfl,vdbl,hdbl,hdbl,hdbl,hdbl]; ring
    apply ih (sepD s) (dbl x) (dbl y)
    · rw [hh,show dbl x - dbl y = dbl (x-y) from rfl,hdbl]; linarith
    · rw [m,← mul_assoc,← pow_succ]; exact h

theorem finiteSource (s : Sep G) (x y : T → G) (d : H (pair (x-y) x) < 2 * H (x-y))
    (h : 0 < gap x y) : Ingleton.Beats (1/9) := by
  let v := 45 * (disp (pair (x-y) x) + 2 * disp (x-y))
  let b := max (v / gap x y) 0 + 1
  have bp : 0 < b := by dsimp [b]; positivity
  have p : 0 < margin x y b := by
    change 0 < gap x y - v/b
    rw [sub_pos,div_lt_iff bp,mul_comm,← div_lt_iff h]
    exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  obtain ⟨k,e⟩ := pow_unbounded_of_one_lt ((65 * log 11 + 45 * (2 * log 2 + 3*b)) /
    margin x y b) (show (1:ℝ) < 2 by norm_num)
  exact boost s x y d b bp k ((div_lt_iff p).mp e)
end IX
#print axioms IX.finiteSource
