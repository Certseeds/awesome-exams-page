module

public import awesome_exams.ma212.final.y2022_spring.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p1_3

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 选择题 1-3

题面：随机变量 $X$ 和 $Y$ 的方差相等且不为零，则 $X$ 和 $Y$ 的相关系数为
$\rho_{XY}=1$ 的充分必要条件是( )
- (A) $\operatorname{Cov}(X+Y,X)=0$；
- (B) $\operatorname{Cov}(X+Y,Y)=0$；
- (C) $\operatorname{Cov}(X+Y,X-Y)=0$；
- (D) $\operatorname{Cov}(X-Y,X)=0$。

独立核算：
设 $\operatorname{Var}(X)=\operatorname{Var}(Y)=v>0$，
$c=\operatorname{Cov}(X,Y)$，则 $\rho_{XY}=c/v$，故
$\rho_{XY}=1\iff c=v$。逐项计算：
- (A) $\operatorname{Cov}(X+Y,X)=v+c$，等于 $0\iff c=-v\iff\rho_{XY}=-1$；
- (B) $\operatorname{Cov}(X+Y,Y)=c+v$，同样对应 $\rho_{XY}=-1$；
- (C) $\operatorname{Cov}(X+Y,X-Y)=v-c+c-v=0$ 恒成立，与 $\rho_{XY}$ 无关；
- (D) $\operatorname{Cov}(X-Y,X)=v-c$，等于 $0\iff c=v\iff\rho_{XY}=1$。
故正确选项为 (D)。
-/

/-- 1-3 题：在 $X,Y$ 二阶矩有限、方差相等且为正时，
$\rho_{XY}=1$ 当且仅当 $\operatorname{Cov}(X-Y,X)=0$（选项 D）；
同时给出反例否定 (A)、(B)、(C)。 -/
abbrev p1_3_stmt : Prop :=
  (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ),
    MemLp X 2 P → MemLp Y 2 P →
    variance X P = variance Y P → 0 < variance X P →
    (corrCoeff P X Y = 1 ↔ cov[fun ω => X ω - Y ω, X; P] = 0)) ∧
  ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ),
    MemLp X 2 P → MemLp Y 2 P →
    variance X P = variance Y P → 0 < variance X P →
    (corrCoeff P X Y = 1 ↔ cov[fun ω => X ω + Y ω, X; P] = 0)) ∧
  ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ),
    MemLp X 2 P → MemLp Y 2 P →
    variance X P = variance Y P → 0 < variance X P →
    (corrCoeff P X Y = 1 ↔ cov[fun ω => X ω + Y ω, Y; P] = 0)) ∧
  ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ),
    MemLp X 2 P → MemLp Y 2 P →
    variance X P = variance Y P → 0 < variance X P →
    (corrCoeff P X Y = 1 ↔ cov[fun ω => X ω + Y ω, fun ω => X ω - Y ω; P] = 0))

end

end awesome_exams.ma212.final.y2022_spring.p1_3
