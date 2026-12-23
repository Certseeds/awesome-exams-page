module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2021_fall.p2

open MeasureTheory
open scoped intervalIntegral

@[expose] public section

/-!
# MA101a 2021 秋 期末 第 2 题（计算下列定积分）

原题面（二、计算下列定积分）：

- 2-a：$\int_0^\pi x\sin x\,dx$；
- 2-b：$\int_0^2 \frac{x^3}{1+x^2}\,dx$；
- 2-c：$\int_0^{2\pi}\sin^n x\,dx,\ n\in\mathbb N$。

形式化约定与结果：

- 2-a：$\int_0^\pi x\sin x\,dx=\pi$。
- 2-b：$\int_0^2 \frac{x^3}{1+x^2}\,dx=2-\frac12\ln 5$。
  注意 $x^3/(1+x^2)=x-\frac{x}{1+x^2}$，故原函数为
  $\frac{x^2}{2}-\frac12\ln(1+x^2)$。
- 2-c：$\int_0^{2\pi}\sin^n x\,dx$ 按 $n$ 的奇偶性给出闭式结果：
  奇数为 $0$，偶数 $n=2k$ 为 $2\pi\frac{(2k)!}{4^k(k!)^2}$。
- `p2_stmt` 为上述三个定积分结论的合取。
-/

/-- 2-a：$\int_0^\pi x\sin x\,dx=\pi$。 -/
abbrev p2_a_stmt : Prop :=
  ∫ x in (0 : ℝ)..Real.pi, x * Real.sin x = Real.pi

/-- 2-b：$\int_0^2 \frac{x^3}{1+x^2}\,dx=2-\frac12\ln 5$。 -/
abbrev p2_b_stmt : Prop :=
  ∫ x in (0 : ℝ)..2, x ^ 3 / (1 + x ^ 2) = 2 - (1 / 2) * Real.log 5

/-- 2-c：对一切 $n:\mathbb N$，若 $n=2k+1$ 为奇数则
$\int_0^{2\pi}\sin^{2k+1} x\,dx=0$；若 $n=2k$ 为偶数则
$\int_0^{2\pi}\sin^{2k} x\,dx=2\pi\cdot\frac{(2k)!}{4^k (k!)^2}$。 -/
abbrev p2_c_stmt : Prop :=
  (∀ k : ℕ, ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x ^ (2 * k + 1) = 0) ∧
    (∀ k : ℕ,
      ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x ^ (2 * k) =
        2 * Real.pi * ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2))

/-- 第 2 题：三个定积分结论同时成立。 -/
abbrev p2_stmt : Prop :=
  p2_a_stmt ∧ p2_b_stmt ∧ p2_c_stmt

end

end awesome_exams.ma101a.final.y2021_fall.p2
