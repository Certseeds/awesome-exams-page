module

public import awesome_exams.ma117.midterm.y2025_fall.p6.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

open Filter Topology

namespace awesome_exams.ma117.midterm.y2025_fall.p6

public section

private lemma hasDerivAt_f6 (x : ℝ) :
    HasDerivAt f6 ((1 - x ^ 2) / (1 + x ^ 2) ^ 2) x := by
  have hnum : HasDerivAt (fun y : ℝ => y) 1 x := by
    simpa using hasDerivAt_id' x
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hden : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    have h := (hasDerivAt_const (x := x) (c := (1 : ℝ))).add hsq
    have hfun : ((fun _ : ℝ => (1 : ℝ)) + fun y : ℝ => y ^ 2) =
        fun y : ℝ => 1 + y ^ 2 := by
      funext y
      simp [Pi.add_apply]
    rw [hfun] at h
    simpa using h
  have hden_ne : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  have hdiv := hnum.div hden hden_ne
  have hfun : (fun y : ℝ => y) / (fun y : ℝ => 1 + y ^ 2) = f6 := by
    funext y
    simp [Pi.div_apply, f6]
  rw [hfun] at hdiv
  convert hdiv using 1
  field_simp [hden_ne]
  ring

private lemma deriv_f6_eq :
    deriv f6 = fun x : ℝ => (1 - x ^ 2) / (1 + x ^ 2) ^ 2 := by
  funext x
  exact (hasDerivAt_f6 x).deriv

private lemma hasDerivAt_deriv_f6 (x : ℝ) :
    HasDerivAt (fun y : ℝ => (1 - y ^ 2) / (1 + y ^ 2) ^ 2)
      (2 * x * (x ^ 2 - 3) / (1 + x ^ 2) ^ 3) x := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hnum : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
    have h := (hasDerivAt_const (x := x) (c := (1 : ℝ))).sub hsq
    have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun y : ℝ => y ^ 2) =
        fun y : ℝ => 1 - y ^ 2 := by
      funext y
      simp [Pi.sub_apply]
    rw [hfun] at h
    simpa using h
  have hbase : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    have h := (hasDerivAt_const (x := x) (c := (1 : ℝ))).add hsq
    have hfun : ((fun _ : ℝ => (1 : ℝ)) + fun y : ℝ => y ^ 2) =
        fun y : ℝ => 1 + y ^ 2 := by
      funext y
      simp [Pi.add_apply]
    rw [hfun] at h
    simpa using h
  have hp := hbase.pow 2
  have hpfun : ((fun y : ℝ => 1 + y ^ 2) ^ 2) =
      fun y : ℝ => (1 + y ^ 2) ^ 2 := by
    funext y
    simp [Pi.pow_apply]
  rw [hpfun] at hp
  have hden : HasDerivAt (fun y : ℝ => (1 + y ^ 2) ^ 2)
      (2 * (1 + x ^ 2) * (2 * x)) x := by
    simpa using hp
  have hden2_ne : ((1 : ℝ) + x ^ 2) ^ 2 ≠ 0 := by positivity
  have hden_ne : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  have hdiv := hnum.div hden hden2_ne
  have hfun : ((fun y : ℝ => 1 - y ^ 2) / fun y : ℝ => (1 + y ^ 2) ^ 2) =
      fun y : ℝ => (1 - y ^ 2) / (1 + y ^ 2) ^ 2 := by
    funext y
    simp [Pi.div_apply]
  rw [hfun] at hdiv
  convert hdiv using 1
  field_simp [hden_ne]
  ring

private lemma deriv2_f6 (x : ℝ) :
    deriv (deriv f6) x = 2 * x * (x ^ 2 - 3) / (1 + x ^ 2) ^ 3 := by
  rw [deriv_f6_eq]
  exact (hasDerivAt_deriv_f6 x).deriv

private lemma deriv2_iter_f6 (x : ℝ) :
    deriv^[2] f6 x = 2 * x * (x ^ 2 - 3) / (1 + x ^ 2) ^ 3 := by
  have h : deriv^[2] f6 x = deriv (deriv f6) x := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero]
    rfl
  rw [h]
  exact deriv2_f6 x

private lemma differentiable_f6 : Differentiable ℝ f6 := fun x =>
  (hasDerivAt_f6 x).differentiableAt

private lemma differentiable_deriv_f6 : Differentiable ℝ (deriv f6) := by
  intro x
  rw [deriv_f6_eq]
  exact (hasDerivAt_deriv_f6 x).differentiableAt

theorem p6_1 : p6_1_stmt := by
  have hmin : IsLocalMin f6 (-1) := by
    unfold IsLocalMin IsMinFilter
    apply Filter.Eventually.of_forall
    intro x
    have hval : f6 (-1) = -1 / 2 := by norm_num [f6]
    have hfx : f6 x = x / (1 + x ^ 2) := rfl
    rw [hval, hfx]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)]
    nlinarith [sq_nonneg (x + 1)]
  have hmax : IsLocalMax f6 1 := by
    unfold IsLocalMax IsMaxFilter
    apply Filter.Eventually.of_forall
    intro x
    have hval : f6 1 = 1 / 2 := by norm_num [f6]
    have hfx : f6 x = x / (1 + x ^ 2) := rfl
    rw [hval, hfx]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)]
    nlinarith [sq_nonneg (x - 1)]
  exact ⟨hmin, by norm_num [f6], hmax, by norm_num [f6]⟩

theorem p6_2 : p6_2_stmt := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hconv1 : ConvexOn ℝ (Set.Ioo (-Real.sqrt 3) 0) f6 := by
    refine convexOn_of_deriv2_nonneg' (convex_Ioo (-Real.sqrt 3) 0)
      differentiable_f6.differentiableOn differentiable_deriv_f6.differentiableOn ?_
    intro x hx
    rw [deriv2_iter_f6]
    have hxneg : x < 0 := hx.2
    have hx2 : x ^ 2 < 3 := by
      have hlt : x < Real.sqrt 3 := by linarith [hx.2, hsqrt_pos]
      have hsq := sq_lt_sq' hx.1 hlt
      rwa [hsqrt_sq] at hsq
    have hprod : 0 < x * (x ^ 2 - 3) :=
      mul_pos_of_neg_of_neg hxneg (by linarith)
    have hnum : 0 < 2 * x * (x ^ 2 - 3) := by
      simpa [mul_assoc] using mul_pos (by norm_num : (0 : ℝ) < 2) hprod
    have hden : 0 < (1 + x ^ 2) ^ 3 := by positivity
    exact (div_pos hnum hden).le
  have hconv2 : ConvexOn ℝ (Set.Ioi (Real.sqrt 3)) f6 := by
    refine convexOn_of_deriv2_nonneg' (convex_Ioi (Real.sqrt 3))
      differentiable_f6.differentiableOn differentiable_deriv_f6.differentiableOn ?_
    intro x hx
    rw [deriv2_iter_f6]
    have hxlt : Real.sqrt 3 < x := hx
    have hxpos : 0 < x := by linarith
    have hx2 : 3 < x ^ 2 := by
      have hlt : -x < Real.sqrt 3 := by linarith
      have hsq := sq_lt_sq' hlt hxlt
      rwa [hsqrt_sq] at hsq
    have hprod : 0 < x * (x ^ 2 - 3) :=
      mul_pos hxpos (by linarith)
    have hnum : 0 < 2 * x * (x ^ 2 - 3) := by
      simpa [mul_assoc] using mul_pos (by norm_num : (0 : ℝ) < 2) hprod
    have hden : 0 < (1 + x ^ 2) ^ 3 := by positivity
    exact (div_pos hnum hden).le
  have hconc1 : ConcaveOn ℝ (Set.Iio (-Real.sqrt 3)) f6 := by
    refine concaveOn_of_deriv2_nonpos' (convex_Iio (-Real.sqrt 3))
      differentiable_f6.differentiableOn differentiable_deriv_f6.differentiableOn ?_
    intro x hx
    rw [deriv2_iter_f6]
    have hxlt : x < -Real.sqrt 3 := hx
    have hxneg : x < 0 := by linarith [hsqrt_pos]
    have hx2 : 3 < x ^ 2 := by
      have hlt : -(-x) < Real.sqrt 3 := by linarith [hxlt, hsqrt_pos]
      have hgt : Real.sqrt 3 < -x := by linarith
      have hsq := sq_lt_sq' hlt hgt
      rw [hsqrt_sq] at hsq
      nlinarith [hsq]
    have hprod : x * (x ^ 2 - 3) < 0 :=
      mul_neg_of_neg_of_pos hxneg (by linarith)
    have hnum : 2 * x * (x ^ 2 - 3) < 0 := by
      simpa [mul_assoc] using mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) hprod
    have hden : 0 < (1 + x ^ 2) ^ 3 := by positivity
    exact (div_neg_of_neg_of_pos hnum hden).le
  have hconc2 : ConcaveOn ℝ (Set.Ioo 0 (Real.sqrt 3)) f6 := by
    refine concaveOn_of_deriv2_nonpos' (convex_Ioo 0 (Real.sqrt 3))
      differentiable_f6.differentiableOn differentiable_deriv_f6.differentiableOn ?_
    intro x hx
    rw [deriv2_iter_f6]
    have hxpos : 0 < x := hx.1
    have hx2 : x ^ 2 < 3 := by
      have hlt : -Real.sqrt 3 < x := by linarith [hx.1, hsqrt_pos]
      have hsq := sq_lt_sq' hlt hx.2
      rwa [hsqrt_sq] at hsq
    have hprod : x * (x ^ 2 - 3) < 0 :=
      mul_neg_of_pos_of_neg hxpos (by linarith)
    have hnum : 2 * x * (x ^ 2 - 3) < 0 := by
      simpa [mul_assoc] using mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) hprod
    have hden : 0 < (1 + x ^ 2) ^ 3 := by positivity
    exact (div_neg_of_neg_of_pos hnum hden).le
  exact ⟨hconv1, hconv2, hconc1, hconc2⟩

end

end awesome_exams.ma117.midterm.y2025_fall.p6
