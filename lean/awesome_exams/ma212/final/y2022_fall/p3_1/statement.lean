module

public import awesome_exams.ma212.final.y2022_fall.p3_1.defs
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p3_1

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 解答题 3-1

原题面：设 $(X,Y)$ 为连续型随机变量，其联合密度函数为
$$f(x,y)=\begin{cases}\dfrac{x}{5}+Cy,& 0<x<1,\ 1<y<5,\\ 0,&\text{otherwise.}\end{cases}$$
(1) 求常数 $C$ 的值；
(2) $X$ 和 $Y$ 是否独立？说明理由；
(3) 求 $P\{X+Y>3\}$。

独立计算与答案：
- (1) $\int_0^1\int_1^5(x/5+Cy)\,dy\,dx=2/5+12C=1$，故 $C=1/20$；
- (2) 边缘密度乘积 $(4x+3)(y+2)/100$ 不等于联合密度
  $x/5+y/20$（在 $(1/4,2)$ 处分别为 $4/25$ 与 $3/20$），故不独立；
- (3) $\int_0^1\int_{3-x}^5(x/5+y/20)\,dy\,dx=11/15$。

形式化约定：
- 3-1(1) 断言 $C=1/20$ 使测度正规化为概率测度，且这是唯一值；
- 3-1(2) 断言在 $C=1/20$ 下坐标投影不满足 `IndepFun`；
- 3-1(3) 断言事件 $\{X+Y>3\}$ 的概率为 $11/15$。
-/

/-- 3-1(1)：常数 $C$ 使联合密度归一化，且唯一值为 $C=1/20$。 -/
abbrev p3_1_1_stmt : Prop :=
  jointMeasure31 (1 / 20) Set.univ = 1 ∧
    ∀ C : ℝ, jointMeasure31 C Set.univ = 1 → C = 1 / 20

/-- 3-1(2)：$X$ 与 $Y$ 不独立。 -/
abbrev p3_1_2_stmt : Prop :=
  ¬ ProbabilityTheory.IndepFun
      (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => p.2)
      (jointMeasure31 (1 / 20))

/-- 3-1(3)：$P\{X+Y>3\}=11/15$。 -/
abbrev p3_1_3_stmt : Prop :=
  (jointMeasure31 (1 / 20)).real {p : ℝ × ℝ | p.1 + p.2 > 3} = 11 / 15

/-- 第 3-1 题三个小问的合取。 -/
abbrev p3_1_stmt : Prop :=
  p3_1_1_stmt ∧ p3_1_2_stmt ∧ p3_1_3_stmt

end

end awesome_exams.ma212.final.y2022_fall.p3_1
