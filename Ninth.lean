import Reduce
noncomputable section
namespace IX
open Real Finset
open scoped Classical
set_option maxHeartbeats 1000000

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000
abbrev Cell := Fin 23
def wt (i : Cell) : ℕ :=
  [1,8,15,4,1,27,152,120,15,8,152,381,152,8,15,120,152,27,1,4,15,8,1][i.val]!
abbrev Sample := Σ i : Cell, Fin (wt i)
theorem totalW : ∑ i, wt i = 1387 := by decide
instance : Nonempty Sample := ⟨⟨0,⟨0,by decide⟩⟩⟩
def X (i : Cell) : F := ↑((i.val+1)/5)
def Y (i : Cell) : F := ↑((i.val+1)%5)
variable {U : Type} [DecidableEq U]
def counts (f : Cell → U) (i : Cell) : ℕ :=
  ∑ j, if f j = f i then wt j else 0
def cert (f : Cell → U) : ℕ := ∏ i, counts f i ^ wt i
def liftC (f : Cell → U) (j : Sample) := f j.1
theorem counts_pos (f : Cell → U) (i : Cell) : 0 < counts f i := by
  have h : ∀ j, 0 < wt j := by decide
  exact lt_of_lt_of_le (h i) (by
    simpa using single_le_sum (f := fun j => if f j = f i then wt j else 0)
      (fun j _ => Nat.zero_le _) (mem_univ i))
theorem cert_pos (f : Cell → U) : 0 < (cert f : ℝ) :=
  Nat.cast_pos.mpr (prod_pos (fun i _ => pow_pos (counts_pos f i) _))

theorem tableH (f : Cell → U) :
    H (liftC f) = log 1387 - log (cert f) / 1387 := by
  have sz : size Sample = 1387 := by simp [size,Sample,Fintype.card_sigma,totalW]
  have c (j : Sample) : cnt (liftC f) j = counts f j.1 := by
    unfold cnt counts
    rw [← univ_sigma_univ,sum_sigma,Nat.cast_sum]
    apply sum_congr rfl; intro i _
    by_cases h : f i = f j.1 <;> simp [liftC,h]
  change (av fun j : Sample => log (size Sample) - log (cnt (liftC f) j)) = _
  simp only [sz,c,av_sub,av_const]
  unfold av cert
  rw [sz,← univ_sigma_univ,sum_sigma,Nat.cast_prod,Real.log_prod]
  · simp [Real.log_pow]
  · intro i _
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (counts_pos f i).ne')

theorem firstTest : cert (X-Y)^2 < 1387^1387 * cert (pair (X-Y) X) := by decide

theorem secondTest :
    (1387^1387)^20 * cert (X-Y)^5 * cert (pair (X-Y) X)^20 <
    cert X ^ 18 * cert Y ^ 18 * cert (X+Y)^9 := by decide

theorem sepF : Sep F := by
  have inv : ∀ z : F, z ≠ 0 → ∃ b, b*z = 1 := by decide
  intro z h
  obtain ⟨b,e⟩ := inv z h
  exact ⟨⟨⟨fun t => b*t,mul_zero _⟩,mul_add b⟩,e⟩

theorem logTest {a b : ℕ} (p : 0 < (a:ℝ)) (e : a < b) : log a < log b :=
  Real.log_lt_log p (Nat.cast_lt.mpr e)

theorem arithmetic (a b c w j : ℕ) (pa : 0 < (a:ℝ)) (pb : 0 < (b:ℝ))
    (pc : 0 < (c:ℝ)) (pw : 0 < (w:ℝ)) (pj : 0 < (j:ℝ))
    (d : w^2 < 1387^1387 * j)
    (e : (1387^1387)^20 * w^5 * j^20 < a^18 * b^18 * c^9) :
    let v := fun n : ℕ => log 1387 - log n / 1387
    v j < 2 * v w ∧ 0 < 5 * v w + 20 * v j - 9 * (2 * v a + 2 * v b + v c) := by
  have ld := logTest (by push_cast; positivity) d
  have le := logTest (by push_cast; positivity) e
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ld le
  rw [Real.log_mul (by positivity) pj.ne'] at ld
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at le
  simp only [Real.log_pow] at ld le
  norm_num only [Nat.cast_ofNat] at ld le
  dsimp only
  constructor <;> linarith

theorem ninth : Ingleton.Beats (1/9) := by
  have h := arithmetic _ _ _ _ _ (cert_pos X) (cert_pos Y) (cert_pos (X+Y))
    (cert_pos (X-Y)) (cert_pos (pair (X-Y) X)) firstTest secondTest
  apply finiteSource sepF (liftC X) (liftC Y)
  · change H (liftC (pair (X-Y) X)) < 2 * H (liftC (X-Y))
    rw [tableH,tableH]; exact h.1
  · change 0 < 5 * H (liftC (X-Y)) + 20 * H (liftC (pair (X-Y) X)) -
      9 * (2 * H (liftC X) + 2 * H (liftC Y) + H (liftC (X+Y)))
    simp only [tableH]; exact h.2
end IX
#print axioms IX.ninth
