module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2025_fall.p3

@[expose] public section

/-!
# MA101a 2025 秋 期末 第 3 题（证明题：Hermite–Hadamard 不等式）

原题面：设 $f(x)$ 为 $[a,b]$ 上的凸函数且可积，求证：
$$f\left(\frac{a+b}{2}\right) \leq \frac{1}{b-a} \int_a^b f(x) dx \leq \frac{f(a) + f(b)}{2}.$$

形式化约定：
- 区间 $[a,b]$ 的凸性用 `ConvexOn ℝ (Set.Icc a b) f`；
- 可积性用 `IntervalIntegrable f MeasureTheory.volume a b`（Lebesgue/Bochner 区间可积性，
  在闭区间凸函数上与黎曼可积等价；不额外假设 $f$ 连续，凸性本身在区间内部连续）；
- 结论按题面写成两个不等式，并显式加前提 `a < b`（原题默认 $a<b$，
  否则 $\frac{1}{b-a}$ 无意义）。
-/

/-- 第 3 题命题（Hermite–Hadamard 不等式）：
设 $a<b$，$f$ 在 $[a,b]$ 上凸且可积，则
$$f\left(\frac{a+b}{2}\right) \le \frac{1}{b-a}\int_a^b f(x)\,dx
  \le \frac{f(a)+f(b)}{2}.$$ -/
abbrev p3_stmt : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ),
    a < b →
    ConvexOn ℝ (Set.Icc a b) f →
    IntervalIntegrable f MeasureTheory.volume a b →
    f ((a + b) / 2) ≤ (1 / (b - a)) * ∫ x in a..b, f x ∧
      (1 / (b - a)) * ∫ x in a..b, f x ≤ (f a + f b) / 2

end

end awesome_exams.ma101a.final.y2025_fall.p3
