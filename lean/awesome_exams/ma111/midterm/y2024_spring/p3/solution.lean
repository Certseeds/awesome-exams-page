module

public import awesome_exams.ma111.midterm.y2024_spring.p3.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2024_spring.p3

universe u

public section

/-- 第 3 题 (3-1)：对任意域 `K`，`polyF K` 与 `X` 互素。 -/
theorem p3_1 : p3_1_stmt.{u} := by
  intro K _ i _
  -- `polyF K = 1 + X * (1 + X + X^2 + X^3)`，故 `1 * polyF K - (1 + X + X^2 + X^3) * X = 1`。
  have hX : IsCoprime (polyF K) Polynomial.X := by
    refine ⟨1, -(1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3), ?_⟩
    simp only [polyF]
    ring
  -- 由 `IsCoprime (polyF K) X` 得 `IsCoprime (polyF K) (X ^ i)`。
  exact hX.pow_right (n := i)

/-- 第 3 题 (3-2)：在商环 `R = K[x]/(f)` 中验证四个指定逆元。 -/
theorem p3_2 : p3_2_stmt.{u} := by
  intro K _
  -- 四个乘积分别对应 `1`、`x * -(x^3+x^2+x+1)`、`x^2 * x^3`、`x^3 * x^2`。
  have h1 :
      AdjoinRoot.mk (polyF K) (1 : Polynomial K) *
          AdjoinRoot.mk (polyF K) (1 : Polynomial K) = 1 := by
    rw [← map_mul, mul_one, map_one]
  have h2 :
      AdjoinRoot.mk (polyF K) Polynomial.X *
          AdjoinRoot.mk (polyF K)
            (-(Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1)) = 1 := by
    rw [← map_mul]
    -- `X * -(X^3+X^2+X+1) = 1 - polyF K`。
    have h : Polynomial.X * -(Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) =
        1 - polyF K := by
      simp only [polyF]
      ring
    rw [h, map_sub, map_one, AdjoinRoot.mk_self, sub_zero]
  have h3 :
      AdjoinRoot.mk (polyF K) (Polynomial.X ^ 2) *
          AdjoinRoot.mk (polyF K) (Polynomial.X ^ 3) = 1 := by
    rw [← map_mul]
    -- `X^2 * X^3 = X^5 = 1 + (X - 1) * polyF K`。
    have h : Polynomial.X ^ 2 * Polynomial.X ^ 3 = 1 + (Polynomial.X - 1) * polyF K := by
      simp only [polyF]
      ring
    rw [h, map_add, map_mul, map_one, AdjoinRoot.mk_self, mul_zero, add_zero]
  refine ⟨h1, h2, h3, ?_⟩
  -- 第四个乘积与第三个交换次序即得。
  rw [mul_comm]
  exact h3

/-- 第 3 题合取形式（可选汇总）。 -/
theorem p3 : p3_1_stmt.{u} ∧ p3_2_stmt.{u} := ⟨p3_1, p3_2⟩

end

end awesome_exams.ma111.midterm.y2024_spring.p3
