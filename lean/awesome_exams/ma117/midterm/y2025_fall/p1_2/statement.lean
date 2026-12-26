module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p1_2

open Filter Topology

@[expose] public section

/-!
# 2025 秋 MA117 期中 第 1-2 题（单选）

题面：设 $f(0) = 0$。下列哪个条件能保证 $f'(0)$ 存在？
(A) $\lim_{h \to 0} \frac{f(1 - \sqrt{1 - h^2})}{h^2}$ 存在；
(B) $\lim_{h \to 0} \frac{f(2h) - f(h)}{h}$ 存在；
(C) $\lim_{h \to 0} \frac{f(h) - f(-h)}{2h}$ 存在；
(D) $\lim_{h \to 0} \frac{f(h^2 - h)}{h}$ 存在。

答案：D。

建模与核验：
- 命题取「D 的极限存在蕴含 `f` 在 `0` 处可导」。
- (D) 的思路：令 $u = h^2 - h$。当 $h \to 0$ 时 $u/h = h - 1 \to -1$，
  故 $\frac{f(u)}{u} = \frac{f(u)/h}{u/h} \to -L$（$L$ 为 D 中极限），
  且对每个充分小的 $u \ne 0$，方程 $h^2 - h = u$ 有根
  $h = (1 - \sqrt{1 + 4u})/2 \to 0$，因此差商沿 $u \to 0$（两侧）都有极限。
- (A) 反例：$f(x) = |x|$ 使 A 中极限为 $1/2$，但 $f$ 在 $0$ 不可导。
- (B)、(C) 反例：阶跃函数 $f(x) = 0$（$x = 0$）或 $1$（$x \ne 0$），
  对 $h \ne 0$ 有 $(f(2h) - f(h))/h = 0$、$(f(h) - f(-h))/(2h) = 0$，
  极限均存在但 $f$ 在 $0$ 不可导。
-/

/-- 第 1-2 题：若 `f 0 = 0` 且 `lim_{h → 0} f (h^2 - h) / h` 存在，则 `f` 在 `0` 处可导（选项 D）。 -/
abbrev p1_2_stmt : Prop :=
  ∀ (f : ℝ → ℝ), f 0 = 0 →
    (∃ L : ℝ, Tendsto (fun h : ℝ => f (h ^ 2 - h) / h) (𝓝[≠] (0 : ℝ)) (𝓝 L)) →
    DifferentiableAt ℝ f 0

end

end awesome_exams.ma117.midterm.y2025_fall.p1_2
