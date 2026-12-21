module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p9

@[expose] public section

/-!
# MA127 2022 春 期末 第九题的给定对象

题面：求函数 $f(x,y)=3x^2+4xy$ 在闭圆盘
$R=\{(x,y)\mid x^2+y^2\le1\}$ 上的最大值与最小值。

$f$ 对应的二次型矩阵
$\begin{pmatrix}3&2\\2&0\end{pmatrix}$ 的特征值为 $4,-1$，
对应单位特征向量分别为 $(2,1)/\sqrt5$ 与 $(-1,2)/\sqrt5$。
-/

/-- 函数 $f(x,y)=3x^2+4xy$。 -/
def f9 (p : ℝ × ℝ) : ℝ :=
  3 * p.1 ^ 2 + 4 * p.1 * p.2

/-- 闭单位圆盘 $R=\{(x,y)\mid x^2+y^2\le1\}$。 -/
def region9 : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- 最大值点之一 $(2/\sqrt5,1/\sqrt5)$。 -/
noncomputable def pt9_max1 : ℝ × ℝ :=
  (2 / Real.sqrt 5, 1 / Real.sqrt 5)

/-- 最大值点之二 $(-2/\sqrt5,-1/\sqrt5)$。 -/
noncomputable def pt9_max2 : ℝ × ℝ :=
  (-2 / Real.sqrt 5, -1 / Real.sqrt 5)

/-- 最小值点之一 $(-1/\sqrt5,2/\sqrt5)$。 -/
noncomputable def pt9_min1 : ℝ × ℝ :=
  (-1 / Real.sqrt 5, 2 / Real.sqrt 5)

/-- 最小值点之二 $(1/\sqrt5,-2/\sqrt5)$。 -/
noncomputable def pt9_min2 : ℝ × ℝ :=
  (1 / Real.sqrt 5, -2 / Real.sqrt 5)

end

end awesome_exams.ma127.final.y2022_spring.p9
