module

public import awesome_exams.ma127.midterm.y2023_spring.p8.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p8

@[expose] public section

theorem p8 : p8_stmt := by
  intro x hx0 hx2
  have hz : |x - 1| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  constructor
  · have hq : |(-((x - 1) ^ 2 / 4) : ℝ)| < 1 := by
      rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (x - 1) ^ 2 / 4)]
      have hsq : (x - 1) ^ 2 < 1 := by
        have := (abs_lt.mp hz).1
        have := (abs_lt.mp hz).2
        nlinarith
      linarith
    have hgeom := hasSum_geometric_of_abs_lt_one hq
    have hterm : ∀ n : ℕ,
        (-1 : ℝ) ^ n / (4 : ℝ) ^ n * (x - 1) ^ (2 * n) =
          (-((x - 1) ^ 2 / 4) : ℝ) ^ n := by
      intro n
      rw [show (-((x - 1) ^ 2 / 4) : ℝ) = (-1 : ℝ) * (x - 1) ^ 2 / 4 by ring]
      rw [div_pow, mul_pow, ← pow_mul]
      ring
    have hval : (1 - (-((x - 1) ^ 2 / 4) : ℝ))⁻¹ = 4 / (x ^ 2 - 2 * x + 5) := by
      have hpos : x ^ 2 - 2 * x + 5 ≠ 0 := by
        have : x ^ 2 - 2 * x + 5 = (x - 1) ^ 2 + 4 := by ring
        nlinarith [sq_nonneg (x - 1)]
      field_simp
      ring
    have hsum1 : HasSum
        (fun n : ℕ => (-1 : ℝ) ^ n / (4 : ℝ) ^ n * (x - 1) ^ (2 * n))
        ((1 - (-((x - 1) ^ 2 / 4) : ℝ))⁻¹) :=
      hgeom.congr_fun (fun n => hterm n)
    rwa [hval] at hsum1
  · have hneg : |(-(x - 1) : ℝ)| < 1 := by rwa [abs_neg]
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -(x - 1)) hneg).mul_left (-1)
    have hterm : ∀ n : ℕ,
        (-1 : ℝ) ^ n * (x - 1) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) =
          (-1) * ((-(x - 1)) ^ (n + 1) / (((n : ℝ) + 1))) := by
      intro n
      rw [show (-(x - 1) : ℝ) = (-1 : ℝ) * (x - 1) by ring, mul_pow]
      push_cast
      ring
    have hval : (-1) * (-Real.log (1 - -(x - 1))) = Real.log x := by
      have h1 : 1 - (-(x - 1)) = x := by ring
      rw [h1]
      ring
    have hsum2 : HasSum
        (fun n : ℕ => (-1 : ℝ) ^ n * (x - 1) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
        ((-1) * (-Real.log (1 - -(x - 1)))) :=
      hlog.congr_fun (fun n => hterm n)
    rwa [hval] at hsum2

end

end awesome_exams.ma127.midterm.y2023_spring.p8
