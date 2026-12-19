module

public import awesome_exams.ma101a.final.y2021_fall.p1.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv


set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2021_fall.p1

public section

theorem p1_a : p1_a_stmt := by
  intro x
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    convert hasDerivAt_pow 2 x using 1
    ring
  have hbase : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add hsq using 1
    ring
  have hinner : 1 + x ^ 2 ≠ 0 := by positivity
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y ^ 2))
      ((1 + x ^ 2)⁻¹ * (2 * x)) x := by
    convert (Real.hasDerivAt_log hinner).comp x hbase using 1
    ext y
    simp
  have hprod : HasDerivAt (fun y : ℝ => (1 + y ^ 2) * Real.log (1 + y ^ 2))
      ((2 * x) * Real.log (1 + x ^ 2) + (1 + x ^ 2) * ((1 + x ^ 2)⁻¹ * (2 * x))) x := by
    convert hbase.mul hlog using 1
  have hterm1 : HasDerivAt
      (fun y : ℝ => (1 / 2) * (1 + y ^ 2) * Real.log (1 + y ^ 2))
      ((1 / 2) * ((2 * x) * Real.log (1 + x ^ 2) +
        (1 + x ^ 2) * ((1 + x ^ 2)⁻¹ * (2 * x)))) x := by
    convert hprod.const_mul (1 / 2 : ℝ) using 1
    ext y
    ring
  have hterm2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
    convert hsq.div_const 2 using 1
    ring
  have hsub := hterm1.sub hterm2
  unfold Fa
  convert hsub using 1
  field_simp [hinner]
  ring

theorem p1_b : p1_b_stmt := by
  intro x hcos
  have htan : HasDerivAt Real.tan (1 / Real.cos x ^ 2) x :=
    Real.hasDerivAt_tan hcos
  have htan2 : HasDerivAt (fun y : ℝ => (1 / 2) * Real.tan y ^ 2)
      ((1 / 2) * (2 * Real.tan x ^ (2 - 1) * (1 / Real.cos x ^ 2))) x := by
    convert (htan.pow 2).const_mul (1 / 2 : ℝ) using 1
  have hcos' : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
  have hlogcos : HasDerivAt (fun y : ℝ => Real.log (Real.cos y))
      (-Real.sin x / Real.cos x) x := by
    convert hcos'.log hcos using 1
  have hsum := htan2.add hlogcos
  unfold Fb
  convert hsum using 1
  · ext y
    simp [Real.log_abs]
  · rw [Real.tan_eq_sin_div_cos]
    have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    have hsc' : 1 + -Real.cos x ^ 2 = Real.sin x ^ 2 := by linarith
    norm_num
    field_simp [hcos]
    rw [hsc']
    ring

theorem p1_c : p1_c_stmt := by
  intro x hx
  have hx1 : x + 1 ≠ 0 := by
    intro h
    apply hx
    linarith
  have hlog1 : HasDerivAt (fun y : ℝ => Real.log (y + 1)) ((x + 1)⁻¹) x := by
    have h : HasDerivAt (fun y : ℝ => y + 1) 1 x := by
      convert (hasDerivAt_id x).add_const (1 : ℝ) using 1
      ext y
      simp
    convert h.log hx1 using 1
    field_simp [hx1]
  have hbase2 : HasDerivAt (fun y : ℝ => y ^ 2 + 2 * y + 5) (2 * x + 2) x := by
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      convert hasDerivAt_pow 2 x using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      convert (hasDerivAt_id x).const_mul (2 : ℝ) using 1
      · ext y
        simp
      · ring
    have h5 : HasDerivAt (fun _ : ℝ => (5 : ℝ)) 0 x := hasDerivAt_const x 5
    convert (hsq.add h2).add h5 using 1
    ring
  have hpos2 : 0 < x ^ 2 + 2 * x + 5 := by nlinarith [sq_nonneg (x + 1)]
  have hlog2 : HasDerivAt (fun y : ℝ => Real.log (y ^ 2 + 2 * y + 5))
      ((2 * x + 2) / (x ^ 2 + 2 * x + 5)) x := by
    convert hbase2.log (ne_of_gt hpos2) using 1
  have hterm1 : HasDerivAt (fun y : ℝ => 2 * Real.log (y + 1))
      (2 * (x + 1)⁻¹) x := by
    convert hlog1.const_mul 2 using 1
  have hterm2 : HasDerivAt (fun y : ℝ => (1 / 2) * Real.log (y ^ 2 + 2 * y + 5))
      ((1 / 2) * ((2 * x + 2) / (x ^ 2 + 2 * x + 5))) x := by
    convert hlog2.const_mul (1 / 2 : ℝ) using 1
  have hsum := hterm1.add hterm2
  unfold Fc
  convert hsum using 1
  · ext y
    simp [Real.log_abs]
  · set q : ℝ := x ^ 2 + 2 * x + 5 with hqdef
    have hq : q ≠ 0 := by
      rw [hqdef]
      exact ne_of_gt hpos2
    field_simp [hx1, hq]
    ring

theorem p1_d : p1_d_stmt := by
  intro x
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * x) x := by
    have h : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      convert hasDerivAt_pow 2 x using 1
      ring
    convert h.add_const (1 : ℝ) using 1
  have hpos : 0 < x ^ 2 + 1 := by positivity
  have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + 1))
      ((2 * x) / (2 * Real.sqrt (x ^ 2 + 1))) x := by
    convert hsq.sqrt (ne_of_gt hpos) using 1
  have hxsqrt : HasDerivAt (fun y : ℝ => y * Real.sqrt (y ^ 2 + 1))
      (Real.sqrt (x ^ 2 + 1) + x * ((2 * x) / (2 * Real.sqrt (x ^ 2 + 1)))) x := by
    convert (hasDerivAt_id x).mul hsqrt using 1
    · ext y
      simp
    · simp
  have hinnerpos : 0 < x + Real.sqrt (x ^ 2 + 1) := by
    have hlt : -x < Real.sqrt (x ^ 2 + 1) := by
      apply Real.lt_sqrt_of_sq_lt
      nlinarith
    linarith
  have hlin : HasDerivAt (fun y : ℝ => y + Real.sqrt (y ^ 2 + 1))
      (1 + (2 * x) / (2 * Real.sqrt (x ^ 2 + 1))) x := by
    convert (hasDerivAt_id x).add hsqrt using 1
    ext y
    simp
  have hlog : HasDerivAt (fun y : ℝ => Real.log (y + Real.sqrt (y ^ 2 + 1)))
      ((x + Real.sqrt (x ^ 2 + 1))⁻¹ * (1 + (2 * x) / (2 * Real.sqrt (x ^ 2 + 1)))) x := by
    convert hlin.log (ne_of_gt hinnerpos) using 1
    field_simp [ne_of_gt hinnerpos]
  have hsum := hxsqrt.add hlog
  have hterm := hsum.const_mul (1 / 2 : ℝ)
  unfold Fd
  convert hterm using 1
  · have hsqpos : 0 < Real.sqrt (x ^ 2 + 1) := Real.sqrt_pos.mpr hpos
    have hinner_ne : x + Real.sqrt (x ^ 2 + 1) ≠ 0 := ne_of_gt hinnerpos
    set r : ℝ := Real.sqrt (x ^ 2 + 1) with hr
    have hr2 : r ^ 2 = x ^ 2 + 1 := by
      rw [hr]
      exact Real.sq_sqrt (le_of_lt hpos)
    have hrpos : 0 < r := by simpa [hr] using hsqpos
    have hxr : x + r ≠ 0 := by simpa [hr] using hinner_ne
    change r = 1 / 2 * (r + x * (2 * x / (2 * r)) +
      (x + r)⁻¹ * (1 + 2 * x / (2 * r)))
    field_simp [hrpos.ne', hxr]
    nlinarith [hr2, sq_nonneg r, hrpos]

theorem p1 : p1_stmt := ⟨p1_a, p1_b, p1_c, p1_d⟩

end

end awesome_exams.ma101a.final.y2021_fall.p1
