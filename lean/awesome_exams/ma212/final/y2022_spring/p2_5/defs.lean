module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-5 的给定对象

题面：设随机变量 $X\sim U(0,1)$，$Y\sim U(0,1)$，且 $X$ 与 $Y$ 独立，
记 $(X,Y)$ 的概率密度为 $f(x,y)$，则 $f(\frac12,\frac12)=$
$\underline{\quad\quad\quad}$。

这里用 $(0,1)$ 上的均匀密度定义 $U(0,1)$ 分布，并由独立性给出联合密度。
-/

/-- 区间 $(0,1)$ 上均匀分布 $U(0,1)$ 的密度函数。 -/
noncomputable def uniformPDF05 (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then 1 else 0

/-- $U(0,1)$ 分布测度。 -/
noncomputable def uniformUnit05 : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (uniformPDF05 x))

/-- 两个独立 $U(0,1)$ 变量的联合密度函数
$f(x,y)=f_X(x)f_Y(y)$。 -/
noncomputable def jointPDF05 (p : ℝ × ℝ) : ℝ :=
  uniformPDF05 p.1 * uniformPDF05 p.2

/-- 对应的联合分布测度（对二维 Lebesgue 测度取 `withDensity`）。 -/
noncomputable def jointLaw05 : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF05 p))

end

end awesome_exams.ma212.final.y2022_spring.p2_5
