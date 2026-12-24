module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p3_1

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 解答题 3-1 的给定概念

原题面：设 $(X,Y)$ 为连续型随机变量，其联合密度函数为
$$f(x,y)=\begin{cases}\dfrac{x}{5}+Cy,& 0<x<1,\ 1<y<5,\\ 0,&\text{otherwise.}\end{cases}$$
(1) 求常数 $C$ 的值；
(2) $X$ 和 $Y$ 是否独立？说明理由；
(3) 求 $P\{X+Y>3\}$。

独立计算：
1. 归一化：
   $$\int_0^1\!\int_1^5\left(\frac{x}{5}+Cy\right)\,dy\,dx
   =\int_0^1\left(\frac{4x}{5}+12C\right)dx
   =\frac25+12C=1,$$
   故 $C=\dfrac{1}{20}$。
2. 边缘密度为
   $$f_X(x)=\frac{4x+3}{5}\ (0<x<1),\qquad
   f_Y(y)=\frac{2+y}{20}\ (1<y<5),$$
   其乘积 $(4x+3)(y+2)/100$ 与 $f(x,y)=x/5+y/20$ 不相同（例如在
   $x=1/4,y=2$ 处分别为 $4/25$ 与 $3/20$），故 $X,Y$ 不独立。
3. 在 $0<x<1$ 时 $3-x>1$，故
   $$P\{X+Y>3\}=\int_0^1\!\int_{3-x}^5
     \left(\frac{x}{5}+\frac{y}{20}\right)dy\,dx
   =\int_0^1\frac{16+22x+7x^2}{40}\,dx=\frac{11}{15}.$$

形式化约定：联合密度与相应平面测度由 `jointPDF31 C`、`jointMeasure31 C` 定义；
独立性的否定用 Mathlib 的 `ProbabilityTheory.IndepFun` 表达；
概率用 `Measure.real` 表示。
-/

/-- 3-1 的联合密度函数 $f_C(x,y)$。 -/
noncomputable def jointPDF31 (C x y : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 ∧ 1 < y ∧ y < 5 then x / 5 + C * y else 0

/-- 由联合密度 $f_C$ 诱导的 $(\mathbb R^2)$ 上的测度。 -/
noncomputable def jointMeasure31 (C : ℝ) : Measure (ℝ × ℝ) :=
  MeasureTheory.volume.withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF31 C p.1 p.2))

end

end awesome_exams.ma212.final.y2022_fall.p3_1
