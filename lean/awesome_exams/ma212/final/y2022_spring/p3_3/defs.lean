module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p3_3

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 第 3-3 题的给定对象

题面：假设连续型随机变量 $X$ 和 $Y$ 的联合概率密度函数为
$$
f(x,y)=\begin{cases}be^{-3x-2y},&x>0,\ y>0,\\0,&\text{otherwise}.\end{cases}
$$
(1) 确定常数 $b$；
(2) 求 $X$ 和 $Y$ 的边缘概率密度函数 $f_X(x)$ 和 $f_Y(y)$，
并确定（给出原因）它们是否独立。

这里联合密度给定为 `jointPDF33 b x y`，联合测度由 `withDensity` 严格定义；
边缘密度定义为联合密度对另一变量的积分（Fubini 意义下的标准边缘密度），
边缘测度再由边缘密度取 `withDensity`。
-/

/-- 第 3-3 题给定的联合密度函数
$f(x,y)=be^{-3x-2y}\mathbf 1_{\{x>0,y>0\}}$。 -/
noncomputable def jointPDF33 (b x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then b * Real.exp (-(3 * x) - 2 * y) else 0

/-- 由联合密度 `jointPDF33 b` 定义的联合分布测度（对二维 Lebesgue 测度取 `withDensity`）。 -/
noncomputable def jointLaw33 (b : ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF33 b p.1 p.2))

/-- 边缘密度 $f_X(x)=\int_{\mathbb R} f(x,y)\,dy$。 -/
noncomputable def marginalXPDF33 (b x : ℝ) : ℝ :=
  ∫ y : ℝ, jointPDF33 b x y

/-- 边缘密度 $f_Y(y)=\int_{\mathbb R} f(x,y)\,dx$。 -/
noncomputable def marginalYPDF33 (b y : ℝ) : ℝ :=
  ∫ x : ℝ, jointPDF33 b x y

/-- 由边缘密度 $f_X$ 定义的 $X$ 的边缘分布测度。 -/
noncomputable def marginalXLaw33 (b : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (marginalXPDF33 b x))

/-- 由边缘密度 $f_Y$ 定义的 $Y$ 的边缘分布测度。 -/
noncomputable def marginalYLaw33 (b : ℝ) : Measure ℝ :=
  volume.withDensity (fun y : ℝ => ENNReal.ofReal (marginalYPDF33 b y))

/-- `jointPDF33 b` 是合法的联合概率密度：其在整个 $\mathbb R^2$ 上的积分为 $1$。 -/
def IsJointDensity33 (b : ℝ) : Prop :=
  ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (jointPDF33 b p.1 p.2) ∂volume = 1

end

end awesome_exams.ma212.final.y2022_spring.p3_3
