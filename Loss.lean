import Realize
noncomputable section
namespace IX
open Real Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {T G K I U : Type} [Fintype T] [Nonempty T] [AddCommGroup G]
  [Fintype K] [AddCommGroup K] [Fintype I] [Nonempty I]
def dev (x : T → U) := av fun i => |info x i - H x|
def fair (m : I → G →+ K) := ∀ z, z ≠ 0 →
    (av fun i => if m i z = 0 then (1:ℝ) else 0) = 1 / size K

theorem jensen (v : I → ℝ) (hv : ∀ i, 0 < v i) {c : ℝ} (hc : 0 < c) (e : av v ≤ c) :
    (av fun i => log (v i)) ≤ log c := by
  have a := log_avg (fun i => v i / c) (fun i => div_pos (hv i) hc) (by
    rw [← sum_div,div_le_iff₀ hc,mul_comm]; exact (div_le_iff₀ (spos I)).mp e)
  simpa only [Real.log_div (hv _).ne' hc.ne',av_sub,av_const,sub_nonpos] using a

theorem loss (m : I → G →+ K) (hm : fair m) (f : T → U) (x : T → G)
    (rate : H (pair f x) - H f ≤ log (size K)) :
    H (pair f x) - (av fun i => H (pair f (m i ∘ x))) ≤ log 2 + dev (pair f x) + dev f := by
  let y := fun i => pair f (m i ∘ x)
  let z := pair f x
  have count (a : T) : (av fun i => cnt (y i) a) ≤ cnt z a + cnt f a / size K := by
    unfold av cnt
    rw [sum_comm, sum_div, sum_div, ← sum_add_distrib]
    apply sum_le_sum
    intro b _
    by_cases h : f b = f a
    · by_cases g : x b = x a
      · simp only [y,z,pair,Function.comp_apply,Prod.mk.injEq,h,g,and_self,if_true]
        change (av fun _ : I => (1:ℝ)) ≤ _
        rw [av_const]; exact le_add_of_nonneg_right (one_div_nonneg.mpr (spos K).le)
      · have u := hm (x b - x a) (sub_ne_zero.mpr g)
        simpa [av,y,z,pair,h,g,map_sub,sub_eq_zero] using u.le
    · simp [y,z,pair,h]
  have pt (a : T) : info z a - (av fun i => info (y i) a) ≤
      log 2 + |info z a - H z| + |info f a - H f| := by
    have b := cp z a
    have c := cp f a
    have k := spos K
    have d := count a
    let w := max (cnt z a) (cnt f a / size K)
    have wp : 0 < w := b.trans_le (le_max_left _ _)
    have e := jensen (fun i => cnt (y i) a) (fun i => cp _ _) (show 0 < 2*w by positivity)
      (d.trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)))
    rw [Real.log_mul (by norm_num) wp.ne'] at e
    unfold info
    rw [av_sub,av_const]
    have u := abs_nonneg (info z a - H z)
    have v := abs_nonneg (info f a - H f)
    have r := le_abs_self (info z a - H z)
    have s := neg_le_abs (info f a - H f)
    change H z - H f ≤ _ at rate
    unfold info at u v r s
    dsimp only [w] at e
    rcases max_choice (cnt z a) (cnt f a / size K) with q|q
    · rw [q] at e; linarith
    · rw [q,Real.log_div c.ne' k.ne'] at e; linarith
  have e := av_mono pt
  rw [av_sub,av_add,av_add,av_const,av_comm (fun a i => info (y i) a)] at e
  exact e

abbrev F := ZMod 11
abbrev V (n : ℕ) := Fin n → F
def Sep (G : Type) [AddCommGroup G] := ∀ z : G, z ≠ 0 → ∃ a : G →+ F, a z = 1
theorem onto (s : Sep G) {z : G} (h : z ≠ 0) {n : ℕ} (v : V n) :
    ∃ a : G →+ V n, a z = v := by
  obtain ⟨l,e⟩ := s _ h
  refine ⟨⟨⟨fun x i => l x * v i,?_⟩,?_⟩,?_⟩
  · funext i; simp
  · intro x y; funext i; simp [add_mul]
  · funext i; simp [e]

theorem roundRate {r : ℝ} (h : 0 ≤ r) :
    ∃ n, r ≤ log (size (V n)) ∧ log (size (V n)) ≤ r + log 11 := by
  have p : 0 < log 11 := Real.log_pos (by norm_num)
  let n := ⌈r / log 11⌉₊
  refine ⟨n,?_⟩
  have e : log (size (V n)) = n * log 11 := by
    simp [size,V,F,Fintype.card_fun,ZMod.card,Real.log_pow]
  rw [e]
  exact ⟨(div_le_iff₀ p).mp (Nat.le_ceil _),by
    have u := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg h p.le)).le p.le
    rw [add_mul,div_mul_cancel₀ _ p.ne',one_mul] at u
    exact u⟩

theorem uniformMap {J : Type} [Fintype J] [AddCommGroup J] (f : J → K)
    (a : ∀ i j, f (i+j) = f i + f j) (s : Function.Surjective f) :
    (av fun i => if f i = 0 then (1:ℝ) else 0) = 1 / size K := by
  have e (b : K) : (∑ i, if f i = 0 then (1:ℝ) else 0) = ∑ i, if f i = b then 1 else 0 := by
    obtain ⟨j,h⟩ := s b
    apply Fintype.sum_equiv (Equiv.addLeft j)
    intro i; simp [a,h]
  unfold av
  rw [div_eq_div_iff (spos J).ne' (spos K).ne',one_mul,mul_comm]
  calc
    _ = ∑ b : K, ∑ i, if f i = b then (1:ℝ) else 0 := by
      simp only [← e,sum_const,card_univ,nsmul_eq_mul,size]
    _ = _ := by rw [sum_comm]; simp [size]

def homFin [Fintype G] : Fintype (G →+ K) :=
  Fintype.ofInjective (fun f : G →+ K => (f : G → K)) DFunLike.coe_injective

theorem maps [Fintype G] (s : Sep G) (k l : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (m : J → G →+ V k) (n : J → G →+ V l),
      fair m ∧ fair (fun i => (m i).prod (n i)) := by
  letI : Fintype (G →+ V k) := homFin
  letI : Fintype (G →+ V l) := homFin
  refine ⟨(G →+ V k) × (G →+ V l),inferInstance,inferInstance,Prod.fst,Prod.snd,?_,?_⟩
  · intro z h
    apply uniformMap (fun i : (G →+ V k) × (G →+ V l) => i.1 z) (by intros; rfl)
    intro b; obtain ⟨a,e⟩ := onto s h b; exact ⟨(a,0),e⟩
  · intro z h
    apply uniformMap (fun i : (G →+ V k) × (G →+ V l) => (i.1 z,i.2 z)) (by intros; rfl)
    intro b
    obtain ⟨a,e⟩ := onto s h b.1
    obtain ⟨c,d⟩ := onto s h b.2
    exact ⟨(a,c),Prod.ext e d⟩

omit [Nonempty T] in
theorem dropUnit (x : T → U) :
    info (pair (fun _ => ()) x) = info x := by
  funext i; simp [info,cnt,pair]

theorem chooseMaps [Fintype G] (s : Sep G) (w x : T → G) (k l : ℕ)
    (r : H (pair w x) - H w ≤ log (size (V k)))
    (d : H w ≤ log (size (V k)) + log (size (V l))) :
    ∃ (m : G →+ V k) (n : G →+ V l),
      H (pair w (m ∘ x)) + H (pair (m ∘ w) (n ∘ w)) ≥
      H (pair w x) + H w - (2 * log 2 + dev (pair w x) + 2 * dev w) := by
  obtain ⟨J,t,u,m,n,a,b⟩ := maps s k l
  let c := fun _ : T => ()
  have ci : info c = fun _ => 0 := by funext i; simp [info,c,cnt,size]
  have idc : H c = 0 := by rw [H,ci,av_const]
  have dc : dev c = 0 := by simp [dev,idc,ci,av_const]
  have idw : H (pair c w) = H w := congrArg av (dropUnit w)
  have dw : dev (pair c w) = dev w := by unfold dev; rw [idw,dropUnit]
  have h := loss _ b c w (by
    rw [idw,idc,sub_zero,sprod,Real.log_mul (spos _).ne' (spos _).ne']; exact d)
  rw [idw,dw,dc] at h
  let f := fun i => H (pair w (m i ∘ x))
  let g := fun i => H (pair (m i ∘ w) (n i ∘ w))
  have eq (i : J) : H (pair c ((m i |>.prod (n i)) ∘ w)) = g i :=
    congrArg av (dropUnit _)
  simp only [eq] at h
  obtain ⟨i,hi⟩ := find_av (fun i => (0:ℝ) - (f i + g i))
  rw [av_sub,av_const,av_add] at hi
  refine ⟨m i,n i,?_⟩
  change f i + g i ≥ _
  have e : H (pair w x) - av f ≤ _ := loss _ a w x r
  linarith
end IX
#print axioms IX.chooseMaps
