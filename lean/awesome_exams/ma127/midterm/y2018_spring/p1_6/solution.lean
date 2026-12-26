module

public import awesome_exams.ma127.midterm.y2018_spring.p1_6.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_6

@[expose] public section

private noncomputable def fx16 (x y : ℝ) : ℝ :=
  y * (x ^ 4 + 4 * x ^ 2 * y ^ 2 - y ^ 4) / (x ^ 2 + y ^ 2) ^ 2

private noncomputable def fy16 (x y : ℝ) : ℝ :=
  x * (x ^ 4 - 4 * x ^ 2 * y ^ 2 - y ^ 4) / (x ^ 2 + y ^ 2) ^ 2

private lemma f16_swap (x y : ℝ) : f16 (y, x) = - f16 (x, y) := by
  by_cases h0 : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp [f16]
  · have hxy : (x, y) ≠ ((0 : ℝ), (0 : ℝ)) := by
      intro h
      exact h0 ⟨by simpa using congrArg Prod.fst h, by simpa using congrArg Prod.snd h⟩
    have hyx : (y, x) ≠ ((0 : ℝ), (0 : ℝ)) := by
      intro h
      exact h0 ⟨by simpa using congrArg Prod.snd h, by simpa using congrArg Prod.fst h⟩
    unfold f16
    rw [ite_eq_right hyx, ite_eq_right hxy]
    rw [show y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 by ring]
    rw [← neg_div]
    congr 1
    ring

private lemma fx16_zero_left : (fun s : ℝ => fx16 0 s) = fun s : ℝ => -s := by
  funext s
  by_cases hs : s = 0
  · subst hs
    simp [fx16]
  · have hden : (0 : ℝ) ^ 2 + s ^ 2 ≠ 0 := by
      have : 0 < s ^ 2 := sq_pos_of_ne_zero hs
      nlinarith
    unfold fx16
    field_simp [hden]
    ring

private lemma fy16_eq_neg_fx16_swap (x y : ℝ) : fy16 x y = - fx16 y x := by
  unfold fy16 fx16
  rw [show y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 by ring]
  rw [← neg_div]
  congr 1
  ring

private lemma fy16_zero_right : (fun t : ℝ => fy16 t 0) = fun t : ℝ => t := by
  funext t
  rw [fy16_eq_neg_fx16_swap t 0]
  rw [show fx16 0 t = -t from congrFun fx16_zero_left t]
  ring

private lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
  have h := hasDerivAt_pow 2 x
  convert h using 1
  norm_num

private lemma hasDerivAt_fx16 (x y : ℝ) :
    HasDerivAt (fun t : ℝ => f16 (t, y)) (fx16 x y) x := by
  by_cases hy : y = 0
  · subst hy
    have hfun : (fun t : ℝ => f16 (t, 0)) = fun _ => (0 : ℝ) := by
      funext t
      simp [f16]
    have hval : fx16 x 0 = 0 := by simp [fx16]
    rw [hval, hfun]
    exact hasDerivAt_const (x := x) (c := (0 : ℝ))
  · have hfun : (fun t : ℝ => f16 (t, y)) =
        fun t : ℝ => t * y * (t ^ 2 - y ^ 2) / (t ^ 2 + y ^ 2) := by
      funext t
      have hne : (t, y) ≠ ((0 : ℝ), (0 : ℝ)) := by
        intro h
        exact hy (by simpa using congrArg Prod.snd h)
      simp [f16, hne]
    rw [hfun]
    have hden : x ^ 2 + y ^ 2 ≠ 0 := by
      have hpos : 0 < x ^ 2 + y ^ 2 := by
        nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy]
      exact hpos.ne'
    have hnum1 : HasDerivAt (fun t : ℝ => t * y) y x := hasDerivAt_mul_const y
    have hsub : HasDerivAt (fun t : ℝ => t ^ 2 - y ^ 2) (2 * x) x := by
      have hc : HasDerivAt (fun _ : ℝ => y ^ 2) (0 : ℝ) x := hasDerivAt_const x (y ^ 2)
      have hsum := (hasDerivAt_sq x).fun_sub hc
      simpa using hsum
    have hnum : HasDerivAt (fun t : ℝ => t * y * (t ^ 2 - y ^ 2))
        (y * (x ^ 2 - y ^ 2) + x * y * (2 * x)) x := hnum1.fun_mul hsub
    have hdenfun : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
      have hc : HasDerivAt (fun _ : ℝ => y ^ 2) (0 : ℝ) x := hasDerivAt_const x (y ^ 2)
      have hsum := (hasDerivAt_sq x).fun_add hc
      simpa using hsum
    have hquot := hnum.fun_div hdenfun hden
    convert hquot using 1
    unfold fx16
    field_simp [hden]
    ring

private lemma hasDerivAt_fy16 (x y : ℝ) :
    HasDerivAt (fun s : ℝ => f16 (x, s)) (fy16 x y) y := by
  have hbase := hasDerivAt_fx16 y x
  have hneg := hbase.neg
  have hfun : (-fun t : ℝ => f16 (t, x)) = fun s : ℝ => f16 (x, s) := by
    funext s
    rw [Pi.neg_apply, f16_swap x s]
    ring
  have hval : - fx16 y x = fy16 x y := by
    rw [fy16_eq_neg_fx16_swap x y]
  rw [hfun, hval] at hneg
  exact hneg

private lemma deriv_x_slice (x y : ℝ) :
    deriv (fun t : ℝ => f16 (t, y)) x = fx16 x y :=
  (hasDerivAt_fx16 x y).deriv

private lemma deriv_y_slice (x y : ℝ) :
    deriv (fun s : ℝ => f16 (x, s)) y = fy16 x y :=
  (hasDerivAt_fy16 x y).deriv

private lemma differentiableAt_fx16_second (x y : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => fx16 x s) y := by
  by_cases hx : x = 0
  · subst hx
    rw [fx16_zero_left]
    exact differentiableAt_id.neg
  · unfold fx16
    have hdenpos : 0 < x ^ 2 + y ^ 2 := by
      nlinarith [sq_nonneg y, sq_pos_of_ne_zero hx]
    have hden : x ^ 2 + y ^ 2 ≠ 0 := hdenpos.ne'
    have hnum : DifferentiableAt ℝ
        (fun s : ℝ => s * (x ^ 4 + 4 * x ^ 2 * s ^ 2 - s ^ 4)) y := by
      fun_prop
    have hdenfun : DifferentiableAt ℝ (fun s : ℝ => (x ^ 2 + s ^ 2) ^ 2) y := by
      fun_prop
    have hpow : (x ^ 2 + y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    exact hnum.div hdenfun hpow

private lemma differentiableAt_fy16_first (x y : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => fy16 t y) x := by
  have hfun : (fun t : ℝ => fy16 t y) = fun t : ℝ => - fx16 y t := by
    funext t
    exact fy16_eq_neg_fx16_swap t y
  rw [hfun]
  exact (differentiableAt_fx16_second y x).neg

theorem p1_6 : p1_6_stmt := by
  unfold p1_6_stmt
  constructor
  · intro x y
    unfold HasAllPartialsAt
    refine ⟨(hasDerivAt_fx16 x y).differentiableAt,
      (hasDerivAt_fy16 x y).differentiableAt, ?_, ?_⟩
    · have hfun : (fun s : ℝ => deriv (fun t : ℝ => f16 (t, s)) x) =
          fun s : ℝ => fx16 x s := by
        funext s
        exact deriv_x_slice x s
      rw [hfun]
      exact differentiableAt_fx16_second x y
    · have hfun : (fun t : ℝ => deriv (fun s : ℝ => f16 (t, s)) y) =
          fun t : ℝ => fy16 t y := by
        funext t
        exact deriv_y_slice t y
      rw [hfun]
      exact differentiableAt_fy16_first x y
  · have hmXY : mixedXY f16 0 0 = -1 := by
      unfold mixedXY
      have hfun : (fun s : ℝ => deriv (fun t : ℝ => f16 (t, s)) 0) =
          fun s : ℝ => -s := by
        funext s
        rw [deriv_x_slice 0 s]
        exact congrFun fx16_zero_left s
      rw [hfun]
      exact deriv_neg'' (0 : ℝ)
    have hmYX : mixedYX f16 0 0 = 1 := by
      unfold mixedYX
      have hfun : (fun t : ℝ => deriv (fun s : ℝ => f16 (t, s)) 0) =
          fun t : ℝ => t := by
        funext t
        rw [deriv_y_slice t 0]
        exact congrFun fy16_zero_right t
      rw [hfun]
      exact congrFun deriv_id'' (0 : ℝ)
    rw [hmXY, hmYX]
    norm_num

end

end awesome_exams.ma127.midterm.y2018_spring.p1_6
