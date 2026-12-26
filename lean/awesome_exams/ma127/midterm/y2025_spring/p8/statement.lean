module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p8

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2025 春 期中 第八题

原题面：计算下列极限（不允许使用洛必达法则）。
- 8-1：$\displaystyle\lim_{x\to0}
  \frac{\ln(1+x)\ln(1-x)-\ln(1-x^2)}{x^2\ln(1-\cos x)}$；
- 8-2：$\displaystyle\lim_{x\to0}
  \frac{1-\cos(\ln(1+x^2))}{\sin(x^2)(e^{x^2}-\cos x)}$。

答案（无答案文件，主代理演算核定）：
- 8-1：$0$。分子展开为 $\frac{x^4}{12}+O(x^6)$，
  分母为 $x^2(2\ln|x|-\ln2+o(1))$，故比值趋于 $0$；
- 8-2：$\frac13$。分子 $\sim\frac{x^4}{2}$，
  分母 $\sim x^2\cdot\frac32x^2=\frac32x^4$，故比值趋于 $\frac13$。

形式化约定：
- 两小问均用 `Tendsto ... (𝓝[≠] 0) (𝓝 l)` 表示 $x\to0$ 且 $x\ne0$；
- “不允许使用洛必达法则”无法在命题中编码，记录于模块注释。
-/

/-- 第 8-1 题：
$\displaystyle\lim_{x\to0}
\frac{\ln(1+x)\ln(1-x)-\ln(1-x^2)}{x^2\ln(1-\cos x)}=0$。 -/
abbrev p8_1_stmt : Prop :=
  Tendsto
    (fun x : ℝ =>
      (Real.log (1 + x) * Real.log (1 - x) - Real.log (1 - x ^ 2)) /
        (x ^ 2 * Real.log (1 - Real.cos x)))
    (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ))

/-- 第 8-2 题：
$\displaystyle\lim_{x\to0}
\frac{1-\cos(\ln(1+x^2))}{\sin(x^2)(e^{x^2}-\cos x)}=\frac13$。 -/
abbrev p8_2_stmt : Prop :=
  Tendsto
    (fun x : ℝ =>
      (1 - Real.cos (Real.log (1 + x ^ 2))) /
        (Real.sin (x ^ 2) * (Real.exp (x ^ 2) - Real.cos x)))
    (𝓝[≠] (0 : ℝ)) (𝓝 ((1 : ℝ) / 3))

end

end awesome_exams.ma127.midterm.y2025_spring.p8
