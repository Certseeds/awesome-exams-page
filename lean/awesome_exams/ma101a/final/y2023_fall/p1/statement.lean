module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p1

open Filter
open scoped Topology Interval

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 1 题（计算题 1-1~1-5）

原题面（一、计算题，每小题 5 分，共 25 分）：

- 1-1：求积分 $\int_0^{\frac{\pi}{2}} \sin^3 x \cos^5 x \, dx$；
- 1-2：求积分 $\int_0^{\pi} x^2 \sin x \, dx$；
- 1-3：求极限 $\lim_{n\to\infty} \frac{\pi}{6n}
  \left(\tan\frac{n+1}{6n}\pi+\tan\frac{n+2}{6n}\pi+\cdots+\tan\frac{2n}{6n}\pi\right)$；
- 1-4：求积分 $\int_0^1 \frac{\sqrt{x}}{x^{3/4}+1}\,dx$；
- 1-5：求极限 $\lim_{n\to\infty}
  \left(\frac12\left(1+\frac{\ln 2}{n}\right)^n\right)^n$。

形式化约定：

- 1-1、1-2、1-4 为 Riemann 积分，统一用 `intervalIntegral` 记号
  `∫ x in a..b, ...`；三角函数为 `Real.sin`、`Real.cos`、`Real.tan`，
  平方根为 `Real.sqrt`，$x^{3/4}$ 用实数幂 `x ^ (3 / 4 : ℝ)`，自然对数为
  `Real.log`，指数为 `Real.exp`。
- 1-1 的结果为 $1/24$：由换元 $u=\sin x$ 得
  $\int_0^1 u^3(1-u^2)^2du=\frac14-\frac13+\frac18=\frac1{24}$。
- 1-2 的结果为 $\pi^2-4$：分部积分两次可得原函数
  $-x^2\cos x+2x\sin x+2\cos x$。
- 1-3 中原题把 $n\to\infty$ 的求和写成
  $\sum_{k=n+1}^{2n}\tan\frac{k\pi}{6n}$，现写作 `Finset.Icc (n + 1) (2 * n)`；
  括号外因子为 $\frac{\pi}{6n}$。这是 $\int_{\pi/6}^{\pi/3}\tan x\,dx$ 的右端点
  Riemann 和，极限为 $\frac12\ln 3$。
- 1-4 的结果为 $\frac43(1-\ln 2)$：取原函数
  $\frac43x^{3/4}-\frac43\ln(x^{3/4}+1)$，它在 $0$ 处连续且右导数为被积函数。
- 1-5 中两个 $n$ 次幂都按自然数幂 `^ n` 编码；极限值为
  $\exp\bigl(-\frac{(\ln 2)^2}{2}\bigr)$。注意 $n=0$ 处表达式按 Lean 的约定取值，
  不影响 $n\to\infty$ 的极限。
- `p1_stmt` 为五个小题结论的合取。
-/

/-- 1-1：$\int_0^{\pi/2}\sin^3x\cos^5x\,dx=1/24$。 -/
abbrev p1_1_stmt : Prop :=
  ∫ x in (0 : ℝ)..(Real.pi / 2), (Real.sin x) ^ 3 * (Real.cos x) ^ 5 = 1 / 24

/-- 1-2：$\int_0^{\pi} x^2\sin x\,dx=\pi^2-4$。 -/
abbrev p1_2_stmt : Prop :=
  ∫ x in (0 : ℝ)..Real.pi, x ^ 2 * Real.sin x = Real.pi ^ 2 - 4

/-- 1-3：$\lim_{n\to\infty}\frac{\pi}{6n}\sum_{k=n+1}^{2n}
\tan\frac{k\pi}{6n}=\frac12\ln 3$。 -/
abbrev p1_3_stmt : Prop :=
  Tendsto
    (fun n : ℕ =>
      (Real.pi / (6 * (n : ℝ))) *
        ∑ k ∈ Finset.Icc (n + 1) (2 * n),
          Real.tan ((k : ℝ) * Real.pi / (6 * (n : ℝ))))
    atTop (𝓝 ((1 / 2) * Real.log 3))

/-- 1-4：$\int_0^1\frac{\sqrt{x}}{x^{3/4}+1}\,dx=\frac43(1-\ln 2)$。 -/
abbrev p1_4_stmt : Prop :=
  ∫ x in (0 : ℝ)..1, Real.sqrt x / (x ^ (3 / 4 : ℝ) + 1) = (4 / 3) * (1 - Real.log 2)

/-- 1-5：$\lim_{n\to\infty}\left(\frac12(1+\frac{\ln2}{n})^n\right)^n
=\exp\bigl(-(\ln2)^2/2\bigr)$。 -/
abbrev p1_5_stmt : Prop :=
  Tendsto
    (fun n : ℕ => (1 / 2 * (1 + Real.log 2 / (n : ℝ)) ^ n) ^ n)
    atTop (𝓝 (Real.exp (-(Real.log 2) ^ 2 / 2)))

/-- 第 1 题：五个小题的结论同时成立。 -/
abbrev p1_stmt : Prop :=
  p1_1_stmt ∧ p1_2_stmt ∧ p1_3_stmt ∧ p1_4_stmt ∧ p1_5_stmt

end

end awesome_exams.ma101a.final.y2023_fall.p1
