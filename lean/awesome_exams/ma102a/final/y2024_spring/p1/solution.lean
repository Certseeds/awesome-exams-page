module

public import awesome_exams.ma102a.final.y2024_spring.p1.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2024_spring.p1

open Filter Set
open scoped Topology

public section

/-- 第 1 题：由隐函数方程组求导得到 $y'(x),z'(x)$ 的公式。 -/
theorem p1 : p1_stmt := by
  intro a b y z x dy dz _ hsys hy hz hjac
  -- 求导 H1(t) = F1(b, t, y t, z t)
  let H1 : ℝ → ℝ := fun t => F1 b t (y t) (z t)
  have ht3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
    simpa using (hasDerivAt_pow 3 x)
  have hy3 : HasDerivAt (fun t : ℝ => (y t) ^ 3) (3 * (y x) ^ 2 * dy) x := by
    have h := hy.pow 3
    convert h using 1
  have hz3 : HasDerivAt (fun t : ℝ => (z t) ^ 3) (3 * (z x) ^ 2 * dz) x := by
    have h := hz.pow 3
    convert h using 1
  have hyzprod : HasDerivAt (fun t : ℝ => t * y t) (y x + x * dy) x := by
    have h := (hasDerivAt_id x).mul hy
    convert h using 1
    · ext t
      rfl
    · simp [id_eq]
  have hxyzprod : HasDerivAt (fun t : ℝ => t * y t * z t)
      ((y x + x * dy) * z x + x * y x * dz) x := by
    have h := hyzprod.mul hz
    convert h using 1
  have hcross : HasDerivAt (fun t : ℝ => 3 * (t * y t * z t))
      (3 * ((y x + x * dy) * z x + x * y x * dz)) x := by
    have h := hxyzprod.const_mul 3
    convert h using 1
  have hH1deriv : HasDerivAt H1
      (3 * x ^ 2 + 3 * (y x) ^ 2 * dy + 3 * (z x) ^ 2 * dz -
        3 * ((y x + x * dy) * z x + x * y x * dz)) x := by
    have h0 := (ht3.add hy3).add hz3 |>.sub hcross
    have h := h0.sub_const b
    have hfun : H1 = fun t : ℝ =>
        (t ^ 3 + (y t) ^ 3) + (z t) ^ 3 - 3 * (t * y t * z t) - b := by
      ext t
      simp [H1, F1]
      ring
    rw [hfun]
    exact h
  have hH1const : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
  have hH1zero : HasDerivAt H1 0 x := by
    refine hH1const.congr_of_eventuallyEq ?_
    filter_upwards [hsys] with t ht
    exact ht.1
  have hH1d0 : 3 * x ^ 2 + 3 * (y x) ^ 2 * dy + 3 * (z x) ^ 2 * dz -
      3 * ((y x + x * dy) * z x + x * y x * dz) = 0 := by
    have h1 := hH1deriv.deriv
    have h2 := hH1zero.deriv
    rw [h1] at h2
    exact h2
  -- 求导 H2(t) = F2(a, t, y t, z t)
  let H2 : ℝ → ℝ := fun t => F2 a t (y t) (z t)
  have hH2deriv : HasDerivAt H2 (1 + dy + dz) x := by
    have h := (((hasDerivAt_id x).add hy).add hz).sub_const a
    convert h using 1
    ext t
    simp [H2, F2]
  have hH2const : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
  have hH2zero : HasDerivAt H2 0 x := by
    refine hH2const.congr_of_eventuallyEq ?_
    filter_upwards [hsys] with t ht
    exact ht.2
  have hH2d0 : 1 + dy + dz = 0 := by
    have h := hH2deriv.deriv
    have hz := hH2zero.deriv
    rw [h] at *
    exact hz
  -- 简化线性方程
  have hlin : (x ^ 2 - y x * z x) + ((y x) ^ 2 - x * z x) * dy +
      ((z x) ^ 2 - x * y x) * dz = 0 := by
    nlinarith [hH1d0]
  have hsum_ne : x + y x + z x ≠ 0 := by
    intro hsum
    apply hjac
    simp [jacobian, hsum]
  have hdiff_ne : y x - z x ≠ 0 := by
    intro hdiff
    apply hjac
    simp [jacobian, hdiff]
  have hB : ((y x) ^ 2 - x * z x) - ((z x) ^ 2 - x * y x) =
      (y x - z x) * (x + y x + z x) := by ring
  have hC : ((z x) ^ 2 - x * y x) - (x ^ 2 - y x * z x) =
      (z x - x) * (x + y x + z x) := by ring
  have hprod : (y x - z x) * (x + y x + z x) * dy =
      (z x - x) * (x + y x + z x) := by
    have h := hlin
    have hdz : dz = -1 - dy := by linarith
    rw [hdz] at h
    linear_combination h
  have hprod' : (x + y x + z x) * ((y x - z x) * dy) =
      (x + y x + z x) * (z x - x) := by
    calc
      (x + y x + z x) * ((y x - z x) * dy)
          = ((y x - z x) * (x + y x + z x)) * dy := by ring
      _ = (z x - x) * (x + y x + z x) := hprod
      _ = (x + y x + z x) * (z x - x) := by ring
  have hcancel := mul_left_cancel₀ hsum_ne hprod'
  have hdy : dy = (z x - x) / (y x - z x) := by
    rw [eq_div_iff hdiff_ne, mul_comm]
    exact hcancel
  have hdz : dz = (x - y x) / (y x - z x) := by
    rw [eq_div_iff hdiff_ne]
    have hdz_eq : dz = -1 - dy := by linarith
    rw [hdz_eq]
    calc
      (-1 - dy) * (y x - z x) = -(y x - z x) - (y x - z x) * dy := by ring
      _ = -(y x - z x) - (z x - x) := by rw [hcancel]
      _ = x - y x := by ring
  exact ⟨hdy, hdz⟩

/-- 原题第一式（$b=0$）的恒等式：
$2(x^3+y^3+z^3-3xyz)=(x+y+z)((x-y)^2+(y-z)^2+(z-x)^2)$。 -/
private lemma F1_identity (x y z : ℝ) :
    2 * F1 0 x y z =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
  unfold F1
  ring

/-- 原题（$b=0$）在实数解集上 Jacobi 因子 $(y-z)(x+y+z)$ 恒为零。 -/
theorem p1_degenerate_jacobian {a x y z : ℝ}
    (h1 : F1 0 x y z = 0) (_h2 : F2 a x y z = 0) :
    (y - z) * (x + y + z) = 0 := by
  have hmul : (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) = 0 := by
    rw [← F1_identity, h1]
    ring
  rcases mul_eq_zero.mp hmul with hsum | hsq
  · simp [hsum]
  · have hyz_sq : (y - z) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    have hyz : y - z = 0 := sq_eq_zero_iff.mp hyz_sq
    simp [hyz]

/-- 原题（$b=0$）且 $a\ne0$ 时，实数解必满足 $x=y=z$。 -/
theorem p1_degenerate_eq_of_a_ne_zero {a x y z : ℝ} (ha : a ≠ 0)
    (h1 : F1 0 x y z = 0) (h2 : F2 a x y z = 0) :
    x = y ∧ y = z := by
  have hmul : (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) = 0 := by
    rw [← F1_identity, h1]
    ring
  have hsum : x + y + z = a := by
    have h := h2
    unfold F2 at h
    linarith
  have hsum_ne : x + y + z ≠ 0 := by
    rw [hsum]
    exact ha
  have hsq : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h hsum_ne
    · exact h
  have hxy_sq : (x - y) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  have hyz_sq : (y - z) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hxy_sq),
    sub_eq_zero.mp (sq_eq_zero_iff.mp hyz_sq)⟩

/-- 原题（$b=0$）在局部解系统上关于 $(y,z)$ 的 Jacobi 因子恒为零。 -/
theorem p1_degenerate_system_jacobian {a : ℝ} {y z : ℝ → ℝ} {x : ℝ}
    (hsys : SatisfiesSystem a 0 y z x) :
    jacobian y z x = 0 := by
  have hx := hsys.self_of_nhds
  have hdegen := p1_degenerate_jacobian (a := a) (x := x) (y := y x) (z := z x)
    hx.1 hx.2
  simpa [jacobian] using hdegen

/-- 参数 $b$ 非零时前提确实可满足：给出 $a=6,b=18$ 时在 $x=1$ 附近的显式解函数
$y(x),z(x)$，分别满足方程组、在 $x=1$ 处可微且 Jacobi 因子非零。 -/
theorem p1_nonvacuous :
    ∃ (y z : ℝ → ℝ) (dy dz : ℝ),
      SatisfiesSystem 6 18 y z 1 ∧
      HasDerivAt y dy 1 ∧
      HasDerivAt z dz 1 ∧
      jacobian y z 1 ≠ 0 ∧
      dy = (z 1 - 1) / (y 1 - z 1) ∧
      dz = (1 - y 1) / (y 1 - z 1) := by
  let h : ℝ → ℝ := fun t => 4 - 3 * (t - 2) ^ 2
  let r : ℝ → ℝ := fun t => Real.sqrt (h t)
  let y : ℝ → ℝ := fun t => 3 - (1 / 2) * t - (1 / 2) * r t
  let z : ℝ → ℝ := fun t => 3 - (1 / 2) * t + (1 / 2) * r t
  refine ⟨y, z, -2, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards
      [Ioo_mem_nhds (show (19 / 20 : ℝ) < 1 by norm_num)
        (show (1 : ℝ) < 21 / 20 by norm_num)] with t ht
    have hrad : 0 ≤ h t := by
      dsimp [h]
      nlinarith [ht.1, ht.2]
    have hr_sq : (r t) ^ 2 = 4 - 3 * (t - 2) ^ 2 := by
      dsimp [r]
      exact Real.sq_sqrt hrad
    have hyzsum : t + y t + z t = 6 := by
      dsimp [y, z]
      ring
    have hS : t ^ 2 + (y t) ^ 2 + (z t) ^ 2 - t * y t - y t * z t - z t * t = 3 := by
      dsimp [y, z]
      ring_nf
      rw [hr_sq]
      ring
    constructor
    · dsimp [F1]
      have hident : t ^ 3 + (y t) ^ 3 + (z t) ^ 3 - 3 * t * y t * z t =
          (t + y t + z t) *
            (t ^ 2 + (y t) ^ 2 + (z t) ^ 2 - t * y t - y t * z t - z t * t) := by
        ring
      calc
        t ^ 3 + (y t) ^ 3 + (z t) ^ 3 - 3 * t * y t * z t - 18
            = (t + y t + z t) *
                (t ^ 2 + (y t) ^ 2 + (z t) ^ 2 - t * y t - y t * z t - z t * t) - 18 := by
              rw [hident]
        _ = 6 * 3 - 18 := by rw [hyzsum, hS]
        _ = 0 := by norm_num
    · dsimp [F2]
      linarith
  · have hh_deriv : HasDerivAt h 6 1 := by
      have hl : HasDerivAt (fun t : ℝ => t - 2) 1 1 := (hasDerivAt_id 1).sub_const 2
      have hq : HasDerivAt (fun t : ℝ => (t - 2) ^ 2) (-2) 1 := by
        have hm := hl.mul hl
        have hfun : (fun t : ℝ => t - 2) * (fun t : ℝ => t - 2) =
            fun t : ℝ => (t - 2) ^ 2 := by
          ext t
          simp [pow_two]
        rw [hfun] at hm
        convert hm using 1
        norm_num
      have hmul : HasDerivAt (fun t : ℝ => 3 * (t - 2) ^ 2) (-6) 1 := by
        have hm := hq.const_mul 3
        convert hm using 1
        norm_num
      have h0 : HasDerivAt (fun _ : ℝ => (4 : ℝ)) 0 1 := hasDerivAt_const 1 4
      have hsub := h0.sub hmul
      convert hsub using 1; norm_num
    have hh1 : h 1 = 1 := by dsimp [h]; norm_num
    have hr_deriv : HasDerivAt r 3 1 := by
      have hsqrt := hh_deriv.sqrt (by rw [hh1]; norm_num)
      convert hsqrt using 1; rw [hh1]; norm_num
    have h0 : HasDerivAt (fun _ : ℝ => (3 : ℝ)) 0 1 := hasDerivAt_const 1 3
    have ht : HasDerivAt (fun t : ℝ => (1 / 2) * t) (1 / 2) 1 := by
      simpa using (hasDerivAt_id 1).const_mul (1 / 2 : ℝ)
    have hr : HasDerivAt (fun t : ℝ => (1 / 2) * r t) ((1 / 2) * 3) 1 :=
      hr_deriv.const_mul (1 / 2 : ℝ)
    have h := (h0.sub ht).sub hr
    convert h using 1
    norm_num
  · have hh_deriv : HasDerivAt h 6 1 := by
      have hl : HasDerivAt (fun t : ℝ => t - 2) 1 1 := (hasDerivAt_id 1).sub_const 2
      have hq : HasDerivAt (fun t : ℝ => (t - 2) ^ 2) (-2) 1 := by
        have hm := hl.mul hl
        have hfun : (fun t : ℝ => t - 2) * (fun t : ℝ => t - 2) =
            fun t : ℝ => (t - 2) ^ 2 := by
          ext t
          simp [pow_two]
        rw [hfun] at hm
        convert hm using 1
        norm_num
      have hmul : HasDerivAt (fun t : ℝ => 3 * (t - 2) ^ 2) (-6) 1 := by
        have hm := hq.const_mul 3
        convert hm using 1
        norm_num
      have h0 : HasDerivAt (fun _ : ℝ => (4 : ℝ)) 0 1 := hasDerivAt_const 1 4
      have hsub := h0.sub hmul
      convert hsub using 1; norm_num
    have hh1 : h 1 = 1 := by dsimp [h]; norm_num
    have hr_deriv : HasDerivAt r 3 1 := by
      have hsqrt := hh_deriv.sqrt (by rw [hh1]; norm_num)
      convert hsqrt using 1; rw [hh1]; norm_num
    have h0 : HasDerivAt (fun _ : ℝ => (3 : ℝ)) 0 1 := hasDerivAt_const 1 3
    have ht : HasDerivAt (fun t : ℝ => (1 / 2) * t) (1 / 2) 1 := by
      simpa using (hasDerivAt_id 1).const_mul (1 / 2 : ℝ)
    have hr : HasDerivAt (fun t : ℝ => (1 / 2) * r t) ((1 / 2) * 3) 1 :=
      hr_deriv.const_mul (1 / 2 : ℝ)
    have h := (h0.sub ht).add hr
    convert h using 1
    norm_num
  · have hy1 : y 1 = 2 := by dsimp [y, r, h]; norm_num
    have hz1 : z 1 = 3 := by dsimp [z, r, h]; norm_num
    norm_num [jacobian, hy1, hz1]
  · have hy1 : y 1 = 2 := by dsimp [y, r, h]; norm_num
    have hz1 : z 1 = 3 := by dsimp [z, r, h]; norm_num
    rw [hy1, hz1]
    norm_num
  · have hy1 : y 1 = 2 := by dsimp [y, r, h]; norm_num
    have hz1 : z 1 = 3 := by dsimp [z, r, h]; norm_num
    rw [hy1, hz1]
    norm_num

end

end awesome_exams.ma102a.final.y2024_spring.p1
