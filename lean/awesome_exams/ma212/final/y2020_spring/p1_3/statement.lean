module

public import awesome_exams.ma212.final.y2020_spring.p1_3.defs
public import Mathlib.Probability.Moments.Variance

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p1_3

@[expose] public section

open MeasureTheory ProbabilityTheory

/-!
# MA212 2020 春 期末 选择题 1-3

原题面：设 $(X,Y)$ 为二维随机向量，则 $X$ 与 $Y$ 不相关的充分必要条件是( )。
- (A) $X$ 与 $Y$ 相互独立；
- (B) $E(X+Y)=E(X)+E(Y)$；
- (C) $D(XY)=D(X)\cdot D(Y)$；
- (D) $E(XY)=E(X)\cdot E(Y)$。

独立核算：
对二阶矩有限的实随机变量，
$$
\operatorname{Cov}(X,Y)
=\int \bigl(X-E(X)\bigr)\bigl(Y-E(Y)\bigr)\,d\mu
=E(XY)-E(X)E(Y).
$$
因此“不相关”（即 $\operatorname{Cov}(X,Y)=0$）等价于
$E(XY)=E(X)E(Y)$，即选项 (D)。
其余选项均非充要条件：独立性（A）只是不相关的充分条件而非必要条件；
（B）是期望线性性的恒等式，与相关性无关；
（C）对一般随机变量也不等价于不相关（例如取 $X,Y$ 相互独立且
$E(X)=E(Y)=1,\ D(X)=D(Y)=1$，则 $X,Y$ 不相关，但
$D(XY)=E(X^2)E(Y^2)-(E(X)E(Y))^2=2\times 2-1=3\ne 1=D(X)D(Y)$）。

答案：(D)。
-/

/-- 第 1-3 题：对二阶矩有限的实随机变量，不相关（协方差为零）当且仅当
$E(XY)=E(X)E(Y)$（选项 (D)）；同时给出反例证明 (A)、(B)、(C) 均非不相关的充要条件。 -/
abbrev p1_3_stmt : Prop :=
  (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ), MemLp X 2 μ → MemLp Y 2 μ →
    (Uncorrelated X Y μ ↔
      (∫ ω, X ω * Y ω ∂μ) = (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ))) ∧
  ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ), MemLp X 2 μ → MemLp Y 2 μ →
    (Uncorrelated X Y μ ↔ IndepFun X Y μ)) ∧
  ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ), MemLp X 2 μ → MemLp Y 2 μ →
    (Uncorrelated X Y μ ↔
      (∫ ω, X ω + Y ω ∂μ) = (∫ ω, X ω ∂μ) + (∫ ω, Y ω ∂μ))) ∧
  ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ), MemLp X 2 μ → MemLp Y 2 μ →
    (Uncorrelated X Y μ ↔
      variance (fun ω => X ω * Y ω) μ = variance X μ * variance Y μ))

end

end awesome_exams.ma212.final.y2020_spring.p1_3
