module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p1_3

open Filter Topology

@[expose] public section

/-!
# 2025 秋 MA117 期中 第 1-3 题（单选）

题面：设 $y = f(x)$ 与 $y = \sin x$ 在原点有相同的切线，则
$\lim_{x \to +\infty} (2x f(1/(3x)))$ 等于
(A) $1/36$，(B) $4/9$，(C) $9/4$，(D) $36$。

建模与核验：
- 「在原点有相同切线」等价于 $f(0) = \sin 0 = 0$ 且 $f'(0) = \cos 0 = 1$。
- 令 $t = 1/(3x) \to 0^+$，则 $2x f(1/(3x)) = \frac{2}{3} \cdot \frac{f(t)}{t} \to \frac{2}{3}$。
  字面极限真值为 $2/3$，不在选项中。
- 疑题面漏写平方（或所求为 $[2x f(1/(3x))]^2$）：平方后极限为 $4/9$，对应选项 B。
- 因此本文件写两个命题：`p1_3_literal_stmt` 记录字面式子的真值 $2/3$；
  `p1_3_stmt` 记录按选项（平方版）的真值 $4/9$。
-/

/-- 第 1-3 题字面版：`lim_{x → +∞} 2x f(1/(3x)) = 2/3`（该值不在选项中）。 -/
abbrev p1_3_literal_stmt : Prop :=
  ∀ (f : ℝ → ℝ), f 0 = 0 → HasDerivAt f 1 0 →
    Tendsto (fun x : ℝ => 2 * x * f (1 / (3 * x))) atTop (𝓝 (2 / 3))

/-- 第 1-3 题（按选项补平方版）：`lim_{x → +∞} (2x f(1/(3x)))^2 = 4/9`（选项 B）。 -/
abbrev p1_3_stmt : Prop :=
  ∀ (f : ℝ → ℝ), f 0 = 0 → HasDerivAt f 1 0 →
    Tendsto (fun x : ℝ => (2 * x * f (1 / (3 * x))) ^ 2) atTop (𝓝 (4 / 9))

end

end awesome_exams.ma117.midterm.y2025_fall.p1_3
