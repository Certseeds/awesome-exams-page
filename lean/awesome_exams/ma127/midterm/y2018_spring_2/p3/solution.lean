module

public import awesome_exams.ma127.midterm.y2018_spring_2.p3.statement
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p3

@[expose] public section

private lemma exp_hasSum_real (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private noncomputable def a3 (x : ℝ) (n : ℕ) : ℝ :=
  x ^ n / (Nat.factorial n : ℝ)

private noncomputable def b3 (x : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else x * (x ^ (n - 1) / (Nat.factorial (n - 1) : ℝ))

private lemma b3_shift (x : ℝ) (n : ℕ) :
    b3 x (n + 1) = x * (x ^ n / (Nat.factorial n : ℝ)) := by
  unfold b3
  rw [ite_eq_right (Nat.succ_ne_zero n)]
  rfl

private lemma term3_eq (x : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) / (Nat.factorial n : ℝ) * x ^ n = a3 x n + b3 x n := by
  unfold a3 b3
  by_cases hn : n = 0
  · subst n
    simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    rw [ite_eq_right hn]
    have hfac : Nat.factorial n = n * Nat.factorial (n - 1) := by
      have h := Nat.factorial_succ (n - 1)
      rwa [Nat.sub_add_cancel hn1] at h
    have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hfacpos : (Nat.factorial (n - 1) : ℝ) ≠ 0 := by positivity
    have hfacn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have hpow : x * x ^ (n - 1) = x ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn1]
    rw [hfac]
    push_cast
    field_simp [hnpos, hfacpos, hfacn]
    rw [← hpow]
    ring

theorem p3 : p3_stmt := by
  unfold p3_stmt
  intro x
  have ha : HasSum (a3 x) (Real.exp x) := exp_hasSum_real x
  have hx : HasSum (fun n : ℕ => x * (x ^ n / (Nat.factorial n : ℝ)))
      (x * Real.exp x) := (exp_hasSum_real x).mul_left x
  have hb_shift : HasSum (fun n : ℕ => b3 x (n + 1))
      (x * Real.exp x - ∑ i ∈ Finset.range 1, b3 x i) := by
    have hfun : (fun n : ℕ => b3 x (n + 1)) =
        fun n : ℕ => x * (x ^ n / (Nat.factorial n : ℝ)) := by
      funext n
      exact b3_shift x n
    have hb0 : ∑ i ∈ Finset.range 1, b3 x i = 0 := by simp [b3]
    rw [hfun, hb0, sub_zero]
    exact hx
  have hb : HasSum (b3 x) (x * Real.exp x) :=
    (hasSum_nat_add_iff' 1).mp hb_shift
  have hsum : HasSum (fun n : ℕ => a3 x n + b3 x n) (Real.exp x + x * Real.exp x) :=
    ha.add hb
  have htarget : (fun n : ℕ => ((n : ℝ) + 1) / (Nat.factorial n : ℝ) * x ^ n) =
      fun n : ℕ => a3 x n + b3 x n := by
    funext n
    exact term3_eq x n
  rw [htarget]
  convert hsum using 1
  ring

end

end awesome_exams.ma127.midterm.y2018_spring_2.p3
