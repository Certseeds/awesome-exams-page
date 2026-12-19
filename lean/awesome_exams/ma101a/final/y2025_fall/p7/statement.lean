module

public import awesome_exams.ma101a.final.y2025_fall.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2025_fall.p7

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2025 秋 期末 第 7 题（证明题）

原题面：$F(x) = \int_0^x e^{[y]} dy$，$G(t) = \inf_{x \ge 0} [F(x) - t x]$，
求 $\lim\limits_{t \to +\infty} \dfrac{G(t)}{t \ln t}$。

结论为极限等于 $-1$。
-/

/-- 第 7 题命题：$\lim_{t\to+\infty}\frac{G(t)}{t\ln t}=-1$。 -/
abbrev p7_stmt : Prop :=
  Tendsto (fun t : ℝ => G t / (t * Real.log t)) atTop (𝓝 (-1))

end

end awesome_exams.ma101a.final.y2025_fall.p7
