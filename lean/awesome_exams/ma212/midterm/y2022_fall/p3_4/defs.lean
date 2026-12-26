module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 解答题 3-4 的给定对象

原题面：随机变量 $X$ 的密度为
$$f(x)=\begin{cases}kx^2,&0\le x<3,\\0,&\text{其它},\end{cases}$$
令
$$Y=\begin{cases}2,&X\le1,\\X,&1<X<2,\\1,&X\ge2.\end{cases}$$
(1) 求常数 $k$；(2) 求 $Y$ 的分布函数；(3) 求 $P\{X\le Y\}$。

独立核算与答案：
(1) $1=\int_0^3 kx^2\,dx=9k$，故 $k=1/9$。
(2) 按 $X$ 的取值分段：$X\le1$ 时 $Y=2$（质量
$P(X\le1)=1/27$）；$1<X<2$ 时 $Y=X$（密度 $x^2/9$）；
$X\ge2$ 时 $Y=1$（质量 $P(X\ge2)=19/27$）。于是
$$F_Y(y)=\begin{cases}
0,&y<1,\\
\dfrac{y^3+18}{27},&1\le y<2,\\
1,&y\ge2.
\end{cases}$$
（$F_Y(1)=19/27$，在 $y=2$ 处有 $1/27$ 的跳变。）
(3) 当且仅当 $X<2$ 时 $X\le Y$，故
$$P(X\le Y)=P(X<2)
=\int_0^2\frac{x^2}{9}\,dx=\frac8{27}.$$

建模约定：`measureX34 k` 为密度 $kx^2\mathbf 1_{[0,3)}(x)$
关于 Lebesgue 测度的加权测度；`mapY34` 为题面分段映射；
`lawY34` 为其推前测度；`cdfY34` 为答案的分段函数。
-/

/-- $X$ 的密度 $kx^2$（$0\le x<3$），其它为 $0$。 -/
noncomputable def densityX34 (k x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < 3 then k * x ^ 2 else 0

/-- 由 `densityX34 k` 诱导的测度。 -/
noncomputable def measureX34 (k : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (densityX34 k x))

/-- 题面的分段映射 $Y=g(X)$。 -/
noncomputable def mapY34 (x : ℝ) : ℝ :=
  if x ≤ 1 then 2 else if x < 2 then x else 1

/-- $Y$ 的分布测度（$k=1/9$ 时 $X$ 的推前）。 -/
noncomputable def lawY34 : Measure ℝ :=
  (measureX34 ((1 : ℝ) / 9)).map mapY34

/-- $Y$ 的分布函数（题面答案分段形式）。 -/
noncomputable def cdfY34 (y : ℝ) : ℝ :=
  if y < 1 then 0 else if y < 2 then (y ^ 3 + 18) / 27 else 1

end

end awesome_exams.ma212.midterm.y2022_fall.p3_4
