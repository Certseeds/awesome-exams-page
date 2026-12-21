module

public import awesome_exams.ma127.final.y2023_fall.p3.statement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

open Filter
open scoped Topology

namespace awesome_exams.ma127.final.y2023_fall.p3

public section

private lemma partial3_surface_0 (p : P3) : partial3 surfaceF3 0 p = 6 * p 0 := by
  unfold partial3 surfaceF3
  have hfun : (fun t : ℝ => 3 * (Function.update p 0 (p 0 + t)) 0 ^ 2 +
      (Function.update p 0 (p 0 + t)) 1 ^ 2 +
      (Function.update p 0 (p 0 + t)) 2 ^ 2 - 3) =
      fun t : ℝ => 3 * (p 0 + t) ^ 2 + ((p 1) ^ 2 + (p 2) ^ 2 - 3) := by
    funext t
    simp [Function.update]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
  have hpow : HasDerivAt (fun t : ℝ => (p 0 + t) ^ 2) (2 * p 0) 0 := by
    convert hlin.pow 2 using 1
    ring
  have hconst : HasDerivAt (fun _ : ℝ => (p 1) ^ 2 + (p 2) ^ 2 - 3) 0 0 :=
    hasDerivAt_const (0 : ℝ) _
  have h := (hpow.const_mul 3).add hconst
  have hfun2 : (fun t : ℝ => 3 * (p 0 + t) ^ 2 + ((p 1) ^ 2 + (p 2) ^ 2 - 3)) =
      (fun t : ℝ => 3 * (p 0 + t) ^ 2) + (fun _ : ℝ => (p 1) ^ 2 + (p 2) ^ 2 - 3) := by
    funext t
    simp
  rw [hfun2, h.deriv]
  ring

private lemma partial3_surface_1 (p : P3) : partial3 surfaceF3 1 p = 2 * p 1 := by
  unfold partial3 surfaceF3
  have hfun : (fun t : ℝ => 3 * (Function.update p 1 (p 1 + t)) 0 ^ 2 +
      (Function.update p 1 (p 1 + t)) 1 ^ 2 +
      (Function.update p 1 (p 1 + t)) 2 ^ 2 - 3) =
      fun t : ℝ => ((3 * (p 0) ^ 2 - 3) + (p 2) ^ 2) + (p 1 + t) ^ 2 := by
    funext t
    simp [Function.update]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
  have hpow : HasDerivAt (fun t : ℝ => (p 1 + t) ^ 2) (2 * p 1) 0 := by
    convert hlin.pow 2 using 1
    ring
  have hconst : HasDerivAt (fun _ : ℝ => (3 * (p 0) ^ 2 - 3) + (p 2) ^ 2) 0 0 :=
    hasDerivAt_const (0 : ℝ) _
  have h := hconst.add hpow
  have hfun2 : (fun t : ℝ => ((3 * (p 0) ^ 2 - 3) + (p 2) ^ 2) + (p 1 + t) ^ 2) =
      (fun _ : ℝ => (3 * (p 0) ^ 2 - 3) + (p 2) ^ 2) + (fun t : ℝ => (p 1 + t) ^ 2) := by
    funext t
    simp
  rw [hfun2, h.deriv]
  ring

private lemma partial3_surface_2 (p : P3) : partial3 surfaceF3 2 p = 2 * p 2 := by
  unfold partial3 surfaceF3
  have hfun : (fun t : ℝ => 3 * (Function.update p 2 (p 2 + t)) 0 ^ 2 +
      (Function.update p 2 (p 2 + t)) 1 ^ 2 +
      (Function.update p 2 (p 2 + t)) 2 ^ 2 - 3) =
      fun t : ℝ => ((3 * (p 0) ^ 2 - 3) + (p 1) ^ 2) + (p 2 + t) ^ 2 := by
    funext t
    simp [Function.update]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ => p 2 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 2)
  have hpow : HasDerivAt (fun t : ℝ => (p 2 + t) ^ 2) (2 * p 2) 0 := by
    convert hlin.pow 2 using 1
    ring
  have hconst : HasDerivAt (fun _ : ℝ => (3 * (p 0) ^ 2 - 3) + (p 1) ^ 2) 0 0 :=
    hasDerivAt_const (0 : ℝ) _
  have h := hconst.add hpow
  have hfun2 : (fun t : ℝ => ((3 * (p 0) ^ 2 - 3) + (p 1) ^ 2) + (p 2 + t) ^ 2) =
      (fun _ : ℝ => (3 * (p 0) ^ 2 - 3) + (p 1) ^ 2) + (fun t : ℝ => (p 2 + t) ^ 2) := by
    funext t
    simp
  rw [hfun2, h.deriv]
  ring

private lemma grad3_point3 : grad3 point3 = ![6, 0, 0] := by
  funext i
  fin_cases i <;>
    simp [grad3, point3, partial3_surface_0, partial3_surface_1, partial3_surface_2]

private lemma norm3_vec600 : norm3 ![6, 0, 0] = 6 := by
  simp [norm3]

private lemma inwardNormal3_eq : inwardNormal3 = ![-1, 0, 0] := by
  funext i
  fin_cases i <;> simp [inwardNormal3, grad3_point3, norm3_vec600]

private lemma path_inward (t : ℝ) :
    (fun i : Fin 3 => point3 i + t * inwardNormal3 i) = ![1 - t, 0, 0] := by
  funext i
  fin_cases i <;> simp [point3, inwardNormal3_eq, sub_eq_add_neg]

private lemma f3_along_inward (t : ℝ) :
    f3 (fun i : Fin 3 => point3 i + t * inwardNormal3 i) = Real.sqrt ((1 - t) ^ 2) := by
  rw [path_inward]
  simp [f3]

private lemma dirDeriv3_inward : dirDeriv3 inwardNormal3 = -1 := by
  unfold dirDeriv3
  have heq : (fun t : ℝ => f3 (fun i : Fin 3 => point3 i + t * inwardNormal3 i))
      =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => 1 - t) := by
    have hmem : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num)
    filter_upwards [hmem] with t ht
    rw [f3_along_inward t]
    exact Real.sqrt_sq (by linarith [Set.mem_Iio.mp ht])
  rw [heq.deriv_eq]
  have hder : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
    have h : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (0 - 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    simpa using h
  exact hder.deriv

theorem p3 : p3_stmt := by
  unfold p3_stmt
  refine ⟨?_, grad3_point3, inwardNormal3_eq, dirDeriv3_inward⟩
  unfold surfaceF3 point3
  simp

end

end awesome_exams.ma127.final.y2023_fall.p3
