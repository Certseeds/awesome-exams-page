module

public import awesome_exams.ma212.final.y2023_spring.p3_3.defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p3_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 解答题 3-3

原题面：设连续型随机变量 $X,Y$ 相互独立，且密度函数分别为
$f_X(x)=1$（$0\le x\le1$，否则 $0$）和 $f_Y(y)=e^{-y}$（$y>0$，否则 $0$）。
求：
(1) $(X,Y)$ 的联合密度函数 $f(x,y)$；
(2) 期望 $E(XY)$；
(3) $Z=X+Y$ 的密度函数。

独立计算：
(1) 独立时联合密度为边际密度之积：
$f(x,y)=f_X(x)f_Y(y)=\begin{cases}e^{-y},&0\le x\le1,\ y>0,\\0,&\text{其他}.\end{cases}$
(2) $E(X)=\int_0^1 x\,dx=\frac12$，$E(Y)=\int_0^\infty y e^{-y}\,dy=1$；
独立性给出 $E(XY)=E(X)E(Y)=\frac12$。
(3) 卷积：$z<0$ 时 $f_Z(z)=0$；$0\le z\le1$ 时
$$f_Z(z)=\int_0^z e^{-(z-x)}\,dx=1-e^{-z};$$
$z>1$ 时
$$f_Z(z)=\int_0^1 e^{-(z-x)}\,dx=(e-1)e^{-z}.$$
答案：见上述分段表达式，$E(XY)=\frac12$。
-/

/-- 3-3(1)：独立联合密度为 $e^{-y}$（$0\le x\le1,\ y>0$）。 -/
abbrev p3_3_1_stmt : Prop :=
  IsProbabilityMeasure μX33 ∧ IsProbabilityMeasure μY33 ∧
    μJoint33 =
      volume.withDensity
        (fun p : ℝ × ℝ => ENNReal.ofReal (fXY33 p.1 p.2))

/-- 3-3(2)：$E(XY)=1/2$。 -/
abbrev p3_3_2_stmt : Prop :=
  ∫ p : ℝ × ℝ, p.1 * p.2 ∂μJoint33 = 1 / 2

/-- 3-3(3)：$Z=X+Y$ 的密度为题给分段函数 `fZ33`。 -/
abbrev p3_3_3_stmt : Prop :=
  μZ33 = volume.withDensity (fun z : ℝ => ENNReal.ofReal (fZ33 z))

/-- 第 3-3 题：三个小问的结论同时成立。 -/
abbrev p3_3_stmt : Prop :=
  p3_3_1_stmt ∧ p3_3_2_stmt ∧ p3_3_3_stmt

end

end awesome_exams.ma212.final.y2023_spring.p3_3
