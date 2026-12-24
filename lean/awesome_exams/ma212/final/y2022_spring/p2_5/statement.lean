module

public import Mathlib.Probability.HasLaw
public import awesome_exams.ma212.final.y2022_spring.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-5

题面：设随机变量 $X\sim U(0,1)$，$Y\sim U(0,1)$，且 $X$ 与 $Y$ 独立，
记 $(X,Y)$ 的概率密度为 $f(x,y)$，则 $f(\frac12,\frac12)=$
$\underline{\quad\quad\quad}$。

独立核算：$X$ 的密度为 $f_X(x)=1$（$0<x<1$），$Y$ 的密度为
$f_Y(y)=1$（$0<y<1$）。由独立性，联合密度为
$f(x,y)=f_X(x)f_Y(y)$，在 $(0,1)\times(0,1)$ 上恒为 $1$，
故 $f(\frac12,\frac12)=1$。

答案：$1$。
-/

/-- 第 2-5 题：独立 $U(0,1)$ 变量的联合密度在 $(1/2,1/2)$ 处等于 $1$，
且联合分布确由上述联合密度给出。 -/
abbrev p2_5_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ),
    HasLaw X uniformUnit05 P →
    HasLaw Y uniformUnit05 P →
    IndepFun X Y P →
    P.map (fun ω => (X ω, Y ω)) = jointLaw05 ∧
      jointPDF05 ((1 : ℝ) / 2, (1 : ℝ) / 2) = 1

end

end awesome_exams.ma212.final.y2022_spring.p2_5
