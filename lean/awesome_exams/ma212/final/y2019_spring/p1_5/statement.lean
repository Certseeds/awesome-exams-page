module

public import awesome_exams.ma212.final.y2019_spring.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2019 春 期末 选择题 1-5

原题面：随机变量 $X$ 与 $Y$ 相互独立，且都服从标准正态分布 $N(0,1)$，
则下面结论不正确的是
(A) $Z_1=X^2+Y^2\sim \chi^2(2)$；
(B) $Z_2=X+Y\sim N(0,2)$；
(C) $Z_3=\dfrac{X}{\sqrt{Z_1/2}}\sim t(2)$；
(D) $Z_4=\dfrac{X^2}{Y^2}\sim F(1,1)$。

独立计算与答案：**（C）不正确**（应选 C）。

逐项核算：
- (A) 正确：$X^2,Y^2$ 独立同服从 $\chi^2(1)$（即 Gamma($1/2$, 速率$1/2$)），
  由 Gamma 分布对形状参数的可加性，$X^2+Y^2\sim\chi^2(2)$，
  密度为 $\frac12e^{-x/2}\ (x>0)$。
- (B) 正确：独立正态变量之和仍正态，均值 $0+0=0$，
  方差 $1+1=2$，故 $N(0,2)$。
- (C) 错误：$t(2)$ 定义为 $Z/\sqrt{W/2}$，其中 $Z\sim N(0,1)$ 与
  $W\sim\chi^2(2)$ **相互独立**。但题中分母使用
  $Z_1=X^2+Y^2$，与分子 $X$ 不独立。事实上
  $$Z_3=\frac{X}{\sqrt{(X^2+Y^2)/2}}
     =\sqrt2\,\frac{X}{\sqrt{X^2+Y^2}}\in[-\sqrt2,\sqrt2],$$
  取值有界（$t(2)$ 密度在 $(-\infty,\infty)$ 上处处为正，支撑为整个
  $\mathbb R$），所以 $Z_3$ 不可能服从 $t(2)$。更精确地，
  $X^2/(X^2+Y^2)\sim\mathrm{Beta}(\frac12,\frac12)$，故
  $Z_3^2=2\cdot\frac{X^2}{X^2+Y^2}\in(0,2)$。
- (D) 正确：$X^2,Y^2$ 独立同服从 $\chi^2(1)$，
  故 $Z_4=X^2/Y^2$ 是 $\chi^2(1)$ 与 $\chi^2(1)$ 之比（自由度相同），
  服从 $F(1,1)$，密度 $\frac{1}{\pi\sqrt y(1+y)}$ ($y>0$)。

因此形式化命题 `p1_5_stmt` 断言 (A)(B)(D) 的分布结论成立，而 (C) 的
$t(2)$ 分布结论不成立。注意 $Z_3$ 在 $(0,0)$ 处无定义，但该点联合测度为
$0$，推前分布不受影响。
-/

/-- 第 1-5 题：(A)(B)(D) 的分布结论均成立，而 (C) 的 $t(2)$ 结论不成立
（故不正确选项为 (C)）。 -/
abbrev p1_5_stmt : Prop :=
  (Measure.map Z1 normalPair = chiSqMeasure 2) ∧
  (Measure.map Z2 normalPair = ProbabilityTheory.gaussianReal 0 2) ∧
  (Measure.map Z3 normalPair ≠ t2Measure) ∧
  (Measure.map Z4 normalPair = f11Measure)

end

end awesome_exams.ma212.final.y2019_spring.p1_5
