module

public import awesome_exams.ma117.final.y2023_fall.p1_4.defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p1_4

open MeasureTheory

@[expose] public section

/-!
# MA117 2023 秋 期末 选择题 1-4

原题面：若反常积分
$$\int_0^{+\infty}\frac{\arctan x}
  {x^{k+\frac12}\left(1+x^{k-\frac12}\right)}\,dx$$
收敛，则常数 $k$ 必满足
(A) $\dfrac12<k<\dfrac32$；
(B) $k>\dfrac12$；
(C) $k<\dfrac12$；
(D) $1<k<\dfrac32$。

正确选项为 **(A)**，即收敛当且仅当 $\dfrac12<k<\dfrac32$。

计算：被积函数在 $(0,+\infty)$ 上恒正，故反常积分收敛等价于其在
$(0,+\infty)$ 上可积。考察两端：
- $x\to0^+$ 时 $\arctan x\sim x$：
  - 若 $k\le\dfrac12$（从而 $k-\frac12\le0$），$x^{k-\frac12}$ 不趋于 $0$，
    分母主项阶为 $x^{2k}$，被积函数 $\sim x^{1-2k}$，因 $1-2k>-1$，
    在 $0$ 附近收敛（$k=\frac12$ 时有界）；
  - 若 $k>\dfrac12$，$1+x^{k-\frac12}\to1$，被积函数
    $\sim x^{\frac12-k}$，在 $0$ 附近收敛当且仅当
    $\frac12-k>-1$，即 $k<\dfrac32$。
  综合得 $0$ 端收敛当且仅当 $k<\dfrac32$。
- $x\to+\infty$ 时 $\arctan x\to\dfrac\pi2$：
  - 若 $k>\dfrac12$，$1+x^{k-\frac12}\sim x^{k-\frac12}$，分母阶
    $x^{2k}$，被积函数 $\sim\dfrac\pi2 x^{-2k}$，在无穷远收敛当且仅当
    $2k>1$，即 $k>\dfrac12$；
  - 若 $k\le\dfrac12$，$x^{k-\frac12}\le1$，分母阶为 $x^{k+\frac12}$，
    被积函数 $\sim\dfrac\pi2 x^{-(k+\frac12)}$，在无穷远收敛当且仅当
    $k+\frac12>1$，即 $k>\dfrac12$，与 $k\le\dfrac12$ 矛盾。
  综合得无穷远端收敛当且仅当 $k>\dfrac12$。

两端同时收敛即 $\dfrac12<k<\dfrac32$。

形式化约定：
- 被积函数定义在 `defs.lean` 的 `integrand1_4 k` 中，实幂用 `Real.rpow`；
- 被积函数在 $(0,+\infty)$ 上恒正，故反常积分收敛等价于
  `MeasureTheory.IntegrableOn (integrand1_4 k) (Set.Ioi 0)`；
- 命题断言该可积性当且仅当 $\dfrac12<k<\dfrac32$。
-/

/-- 第 1-4 题（正确选项 A）：反常积分
$\int_0^{+\infty}\dfrac{\arctan x}
{x^{k+1/2}(1+x^{k-1/2})}\,dx$ 收敛当且仅当
$\dfrac12<k<\dfrac32$。 -/
abbrev p1_4_stmt : Prop :=
  ∀ k : ℝ,
    IntegrableOn (integrand1_4 k) (Set.Ioi (0 : ℝ)) ↔
      (1 / 2 : ℝ) < k ∧ k < 3 / 2

end

end awesome_exams.ma117.final.y2023_fall.p1_4
