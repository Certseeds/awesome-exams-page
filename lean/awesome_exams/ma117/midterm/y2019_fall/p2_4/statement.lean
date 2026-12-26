module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p2_4

@[expose] public section

open Filter Topology

/-!
# 2019 秋 MA117 期中 第 2-4 题（选择题）

原题面：设 $f(x)$ 定义在 $(-\infty,+\infty)$ 上，
下列哪个说法与“$f(x)$ 在 $x=a$ 可导”等价？

- (A) $\lim_{h \to 0}(f(a+h)+f(a-h)-2 f(a))=0$
- (B) $\lim_{h \to 0} \frac{f(a+h)-f(a-h)}{2 h}$ 存在
- (C) $\lim_{h \to 0} \frac{f(a+h^{2})-f(a)}{h^{2}}$ 存在
- (D) $\lim_{h \to 0} \frac{f(a+h^{3})-f(a)}{h^{3}}$ 存在

官方答案：D（注意选项 B 是常见错误答案）。

`p2_4_stmt` 以充要形式给出 (D) 与 `DifferentiableAt ℝ f a` 等价：
立方映射 `h ↦ h³` 在 `0` 附近是双射且保持去心邻域，
故差商沿 `h³` 的极限存在等价于通常差商极限存在
（可用 `h = cbrt t` 换元互推）。
-/

/-- 第 2-4 题：`f` 在 `a` 可导当且仅当 `(f (a + h³) - f a) / h³`
去心极限存在（选项 D）。 -/
abbrev p2_4_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (a : ℝ),
    DifferentiableAt ℝ f a ↔
      ∃ L : ℝ,
        Filter.Tendsto (fun h : ℝ => (f (a + h ^ 3) - f a) / h ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 L)

end

end awesome_exams.ma117.midterm.y2019_fall.p2_4
