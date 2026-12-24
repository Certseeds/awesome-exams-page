module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.ConditionalProbability

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p3_3

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 解答题 3-3 的给定概念

原题面：设二维随机变量 $(X,Y)$ 在区域
$$D=\{(X,Y)\mid 0<X<1,\ X^2<y<\sqrt X\}$$
上服从均匀分布，令
$$U=\begin{cases}1,&X\le Y,\\0,&X>Y.\end{cases}$$
(1) 写出 $(X,Y)$ 的联合密度函数；
(2) $X$ 和 $Y$ 是否相互独立？给出理由；
(3) 求 $z=U+X$ 的分布函数 $F(z)$。

独立计算：
- $D$ 的面积
  $$\iint_D 1\,dx\,dy=\int_0^1(\sqrt x-x^2)\,dx=\frac23-\frac13=\frac13,$$
  故均匀分布的联合密度为 $f(x,y)=3$（当 $(x,y)\in D$），否则为 $0$。
- $D$ 不是笛卡尔乘积（给定 $x$ 时 $y$ 的取值区间依赖于 $x$），且联合密度
  $3$ 不等于边缘密度之积，故 $X,Y$ 不独立。
- 记 $D_0=\{p\in D:y<x\}$，$D_1=\{p\in D:y\ge x\}$。二者面积均为 $1/6$，
  故 $U\sim\mathrm{Bernoulli}(1/2)$。由
  - $U=0$ 时 $Z=X$，且 $\operatorname{area}\{p\in D_0:x\le t\}
    =\int_0^t(x-x^2)dx=\frac{t^2}{2}-\frac{t^3}{3}$；
  - $U=1$ 时 $Z=X+1$，且
    $\operatorname{area}\{p\in D_1:x\le t\}
    =\int_0^t(\sqrt x-x)dx=\frac23t^{3/2}-\frac{t^2}{2}$
    （$t\in[0,1]$），
  得
  $$F(z)=\begin{cases}
  0,& z\le0,\\
  \dfrac32z^2-z^3,& 0<z\le1,\\
  \dfrac12+2(z-1)^{3/2}-\dfrac32(z-1)^2,& 1<z\le2,\\
  1,& z\ge2.
  \end{cases}$$

形式化约定：`region33` 为区域 $D$，`uniformRegion33` 为
`cond volume region33`；`U33`、`Z33` 为上述 $U,Z$ 作为 $(\mathbb R^2)$ 上函数；
(1) 断言其密度为 $3\mathbf 1_D$，(2) 断言不独立，(3) 断言上述分段分布函数。
-/

/-- 3-3 的区域 $D=\{0<x<1,\ x^2<y<\sqrt x\}$。 -/
def region33 : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ p.1 ^ 2 < p.2 ∧ p.2 < Real.sqrt p.1}

/-- 区域 $D$ 上的均匀概率分布。 -/
noncomputable def uniformRegion33 : Measure (ℝ × ℝ) :=
  ProbabilityTheory.cond MeasureTheory.volume region33

/-- $U=\mathbf 1_{\{X\le Y\}}$。 -/
noncomputable def U33 (p : ℝ × ℝ) : ℝ := if p.1 ≤ p.2 then 1 else 0

/-- $Z=U+X$。 -/
noncomputable def Z33 (p : ℝ × ℝ) : ℝ := p.1 + U33 p

end

end awesome_exams.ma212.final.y2022_fall.p3_3
