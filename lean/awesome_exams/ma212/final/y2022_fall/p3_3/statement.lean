module

public import awesome_exams.ma212.final.y2022_fall.p3_3.defs
public import Mathlib.Probability.Independence.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p3_3

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 解答题 3-3

原题面：设二维随机变量 $(X,Y)$ 在区域
$$D=\{(X,Y)\mid 0<X<1,\ X^2<y<\sqrt X\}$$
上服从均匀分布，令
$$U=\begin{cases}1,&X\le Y,\\0,&X>Y.\end{cases}$$
(1) 写出 $(X,Y)$ 的联合密度函数；
(2) $X$ 和 $Y$ 是否相互独立？给出理由；
(3) 求 $z=U+X$ 的分布函数 $F(z)$。

独立计算与答案：
- (1) 面积为 $1/3$，故联合密度 $f(x,y)=3\mathbf 1_D(x,y)$；
- (2) 不独立（区域 $D$ 非乘积型，密度不能分解为边缘密度乘积）；
- (3) $F(z)=0$（$z\le0$），
  $\frac32z^2-z^3$（$0<z\le1$），
  $\frac12+2(z-1)^{3/2}-\frac32(z-1)^2$（$1<z\le2$），
  $1$（$z\ge2$）。

形式化约定：
(1) 断言 `uniformRegion33` 等于由 $3\mathbf 1_D$ 关于平面 Lebesgue 测度
诱导的测度；(2) 断言坐标投影不满足 `IndepFun`；
(3) 断言对任意 $z\in\mathbb R$，事件 $\{Z\le z\}$ 的实概率等于上述分段函数。
-/

/-- 3-3(1)：$(X,Y)$ 的联合密度为 $3$（在 $D$ 内）与 $0$（在 $D$ 外）。 -/
abbrev p3_3_1_stmt : Prop :=
  uniformRegion33 =
    MeasureTheory.volume.withDensity
      (fun p : ℝ × ℝ => ENNReal.ofReal
        (if 0 < p.1 ∧ p.1 < 1 ∧ p.1 ^ 2 < p.2 ∧ p.2 < Real.sqrt p.1
          then (3 : ℝ) else 0))

/-- 3-3(2)：$X$ 与 $Y$ 不相互独立。 -/
abbrev p3_3_2_stmt : Prop :=
  ¬ ProbabilityTheory.IndepFun
      (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => p.2) uniformRegion33

/-- 3-3(3)：$Z=U+X$ 的分布函数 $F(z)$。 -/
abbrev p3_3_3_stmt : Prop :=
  ∀ z : ℝ,
    uniformRegion33.real {p : ℝ × ℝ | Z33 p ≤ z} =
      if z ≤ 0 then 0
      else if z ≤ 1 then (3 / 2 : ℝ) * z ^ 2 - z ^ 3
      else if z ≤ 2 then
        (1 / 2 : ℝ) + 2 * Real.rpow (z - 1) (3 / 2 : ℝ) -
          (3 / 2 : ℝ) * (z - 1) ^ 2
      else 1

/-- 第 3-3 题三个小问的合取。 -/
abbrev p3_3_stmt : Prop :=
  p3_3_1_stmt ∧ p3_3_2_stmt ∧ p3_3_3_stmt

end

end awesome_exams.ma212.final.y2022_fall.p3_3
