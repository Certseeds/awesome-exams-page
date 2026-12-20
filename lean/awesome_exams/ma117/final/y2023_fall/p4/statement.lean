module

public import awesome_exams.ma117.final.y2023_fall.p4.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p4

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2023 秋 期末 第四题（函数性态）

原题面：考虑函数
$$y=\frac{x^2+4}{2x}.$$
- 4-1：求 $f$ 在哪些点取局部极值，并求函数的局部极值；
- 4-2：求 $f$ 上凹和下凹的开区间；
- 4-3：画出 $f(x)$ 的简略图。

计算：定义域 $x\ne0$，且
$$f(x)=\frac x2+\frac2x,\qquad
f'(x)=\frac12-\frac2{x^2}=\frac{x^2-4}{2x^2},\qquad
f''(x)=\frac4{x^3}.$$
- $f'(x)=0\iff x=\pm2$。
  - $x=-2$ 处 $f''(-2)=4/(-8)<0$，为局部极大点，局部极大值
    $f(-2)=(4+4)/(-4)=-2$；
  - $x=2$ 处 $f''(2)=4/8>0$，为局部极小点，局部极小值
    $f(2)=(4+4)/4=2$。
  由 $f'$ 的符号（$|x|>2$ 时正，$0<|x|<2$ 时负）可知无其他局部极值点。
- 对 $x>0$，$f''(x)=4/x^3>0$，故 $f$ 在 $(0,+\infty)$ 上严格凸
  （向上凹）；对 $x<0$，$f''(x)<0$，故 $f$ 在 $(-\infty,0)$ 上严格凹
  （向下凹）。
- 4-3 为作图题，这里在 `p4_3_stmt` 中形式化绘图所需的全部关键几何特征：
  奇函数对称性、四个单调区间、铅直渐近线 $x=0$ 与斜渐近线 $y=x/2$。

形式化约定：
- 函数定义在 `defs.lean` 的 `f4` 中；讨论局部极值时限定 $x\ne0$；
- “局部极大/极小”用 `IsLocalMax` / `IsLocalMin`；
- 4-2 同时用二阶导数符号与 `StrictConvexOn` / `StrictConcaveOn`
  精确刻画开区间 $(0,+\infty)$ 向上凹、$(-\infty,0)$ 向下凹；
- 4-3 形式化奇对称性、严格单调区间以及铅直/斜渐近线极限行为。
-/

/-- 第 4-1 题：$f(x)=(x^2+4)/(2x)$ 在 $x=-2$ 取局部极大值 $-2$，
在 $x=2$ 取局部极小值 $2$，且定义域内无其他局部极值点。 -/
abbrev p4_1_stmt : Prop :=
  f4 (-2) = -2 ∧
    f4 2 = 2 ∧
    IsLocalMax f4 (-2) ∧
    IsLocalMin f4 2 ∧
    (∀ x : ℝ, x ≠ 0 → IsLocalMax f4 x → x = -2) ∧
    (∀ x : ℝ, x ≠ 0 → IsLocalMin f4 x → x = 2)

/-- 第 4-2 题：$f''(x)=4/x^3$ 在 $(0,+\infty)$ 上为正、
在 $(-\infty,0)$ 上为负，故图像在 $(0,+\infty)$ 上严格凸（向上凹），
在 $(-\infty,0)$ 上严格凹（向下凹）。 -/
abbrev p4_2_stmt : Prop :=
  (∀ x : ℝ, 0 < x → 0 < deriv (deriv f4) x) ∧
    (∀ x : ℝ, x < 0 → deriv (deriv f4) x < 0) ∧
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) f4 ∧
    StrictConcaveOn ℝ (Set.Iio (0 : ℝ)) f4

/-- 第 4-3 题（简略图关键几何特征）：
奇函数对称性、各单调区间、铅直渐近线 $x=0$ 与斜渐近线 $y=x/2$。 -/
abbrev p4_3_stmt : Prop :=
  (∀ x : ℝ, f4 (-x) = -f4 x) ∧
    StrictMonoOn f4 (Set.Iic (-2 : ℝ)) ∧
    StrictMonoOn f4 (Set.Ici (2 : ℝ)) ∧
    StrictAntiOn f4 (Set.Ico (-2 : ℝ) 0) ∧
    StrictAntiOn f4 (Set.Ioc (0 : ℝ) 2) ∧
    Tendsto f4 (𝓝[>] (0 : ℝ)) atTop ∧
    Tendsto f4 (𝓝[<] (0 : ℝ)) atBot ∧
    Tendsto (fun x : ℝ => f4 x - x / 2) atTop (𝓝 (0 : ℝ)) ∧
    Tendsto (fun x : ℝ => f4 x - x / 2) atBot (𝓝 (0 : ℝ))

/-- 第四题总命题：合取 4-1、4-2 与 4-3。 -/
abbrev p4_stmt : Prop :=
  p4_1_stmt ∧ p4_2_stmt ∧ p4_3_stmt

end

end awesome_exams.ma117.final.y2023_fall.p4
