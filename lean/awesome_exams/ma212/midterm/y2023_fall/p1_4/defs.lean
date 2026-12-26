module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 选择题 1-4 的给定对象

原题面：区域 $D$ 由曲线 $y=1/x$ 与直线 $y=0,\ x=1,\ x=e^2$ 围成。
二维随机变量 $(X,Y)$ 在 $D$ 上服从均匀分布，则 $X$ 的边缘密度函数在
$x=2$ 处的值 $f_X(2)$ 等于（ ）
(A) $1/2$；(B) $1/4$；(C) $1/e$；(D) $1/e^2$。

独立核算与答案：区域
$$D=\{(x,y):1<x<e^2,\ 0<y<1/x\}$$
的面积为
$$\int_1^{e^2}\frac1x\,dx=\ln(e^2)=2,$$
故均匀分布的联合密度为 $f(x,y)=\frac12\mathbf 1_D(x,y)$。
于是当 $1<x<e^2$ 时
$$f_X(x)=\int_0^{1/x}\frac12\,dy=\frac{1}{2x},$$
从而 $f_X(2)=\frac14$。正确选项为 (B)。

建模说明：`uniform14` 为区域 $D$ 上归一化的均匀测度
$\frac12\operatorname{volume}_{|D}$；`jointDensity14` 为联合密度，
`marginalDensityX14` 为对 $y$ 积分得到的边缘密度。
-/

/-- 区域 $D=\{(x,y):1<x<e^2,\ 0<y<1/x\}$。 -/
def region14 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < Real.exp 2 ∧ 0 < p.2 ∧ p.2 < 1 / p.1}

/-- $D$ 上归一化的均匀概率测度（密度 $1/2$）。 -/
noncomputable def uniform14 : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 / 2 : ℝ) • volume.restrict region14

/-- 联合概率密度 $f(x,y)=\frac12\mathbf 1_D(x,y)$。 -/
noncomputable def jointDensity14 (x y : ℝ) : ℝ :=
  if 1 < x ∧ x < Real.exp 2 ∧ 0 < y ∧ y < 1 / x then 1 / 2 else 0

/-- $X$ 的边缘概率密度 $f_X(x)=\int_{\mathbb R}f(x,y)\,dy$。 -/
noncomputable def marginalDensityX14 (x : ℝ) : ℝ :=
  ∫ y : ℝ, jointDensity14 x y ∂volume

end

end awesome_exams.ma212.midterm.y2023_fall.p1_4
