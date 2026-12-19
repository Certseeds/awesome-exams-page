module

public import awesome_exams.ma101a.final.y2021_fall.p2.defs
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
- 2-c：$\int_9^{2\pi}\sin^n x\,dx,\ n\in\mathbb N$。

形式化约定与结果：

- 2-a：$\int_0^\pi x\sin x\,dx=\pi$。
- 2-b：$\int_0^2 \frac{x^3}{1+x^2}\,dx=2-\frac12\ln 5$。
  注意 $x^3/(1+x^2)=x-\frac{x}{1+x^2}$，故原函数为
  $\frac{x^2}{2}-\frac12\ln(1+x^2)$。
- 2-c：严格按题面字面下界 $9$、上界 $2\pi$ 形式化（见 `defs.lean` 中的说明）；
  原函数由递推族 `F` 给出，结论为对一切 $n:\mathbb N$，
  $\int_9^{2\pi}\sin^n x\,dx=F_n(2\pi)-F_n(9)$。
- `p2_c_zero_stmt`：按常见本意 $0$ 到 $2\pi$ 补充的积分公式（奇数为 $0$，偶数为 $2\pi\frac{(2k)!}{4^k(k!)^2}$）。
- `p2_stmt` 为上述结论的合取。
-/

/-- 2-a：$\int_0^\pi x\sin x\,dx=\pi$。 -/
abbrev p2_a_stmt : Prop :=
  ∫ x in (0 : ℝ)..Real.pi, x * Real.sin x = Real.pi

/-- 2-b：$\int_0^2 \frac{x^3}{1+x^2}\,dx=2-\frac12\ln 5$。 -/
abbrev p2_b_stmt : Prop :=
  ∫ x in (0 : ℝ)..2, x ^ 3 / (1 + x ^ 2) = 2 - (1 / 2) * Real.log 5

/-- 2-c：对一切 $n:\mathbb N$，
$\int_9^{2\pi}\sin^n x\,dx=F_n(2\pi)-F_n(9)$（按题面字面下界 $9$）。 -/
abbrev p2_c_stmt : Prop :=
  ∀ n : ℕ,
    ∫ x in (9 : ℝ)..(2 * Real.pi), Real.sin x ^ n = F n (2 * Real.pi) - F n 9

/-- 2-c（按题面常见本意 $0$ 到 $2\pi$ 补充）：
对一切 $n:\mathbb N$，若 $n$ 为奇数则 $\int_0^{2\pi}\sin^n x\,dx=0$；
若 $n=2k$ 为偶数则 $\int_0^{2\pi}\sin^{2k} x\,dx=2\pi\cdot\frac{(2k)!}{4^k (k!)^2}$。 -/
abbrev p2_c_zero_stmt : Prop :=
  (∀ k : ℕ, ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x ^ (2 * k + 1) = 0) ∧
    (∀ k : ℕ,
      ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x ^ (2 * k) =
        2 * Real.pi * ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2))

/-- 第 2 题：三个定积分结论同时成立。 -/
abbrev p2_stmt : Prop :=
  p2_a_stmt ∧ p2_b_stmt ∧ p2_c_stmt ∧ p2_c_zero_stmt

end

end awesome_exams.ma101a.final.y2021_fall.p2
