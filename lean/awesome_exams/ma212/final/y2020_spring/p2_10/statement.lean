module

public import awesome_exams.ma212.final.y2020_spring.p2_10.defs
public import Mathlib.Probability.Moments.Variance

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_10

@[expose] public section

open MeasureTheory ProbabilityTheory

/-!
# MA212 2020 春 期末 填空题 2-10

原题面：设 $X_1,X_2,\cdots,X_{10}$ 为来自于总体 $X$ 的一组独立同分布
容量为 $10$ 的样本，总体方差 $D(X)=3$，记
$\bar X=\frac1{10}\sum_{i=1}^{10}X_i$，那么
$E\left(\sum_{i=1}^{10}X_i^2-10(\bar X)^2\right)=$ $\underline{\quad\quad\quad}$。

独立核算：
记 $\mu=E(X)$、$\sigma^2=D(X)=3$。于是 $E(X_i^2)=\sigma^2+\mu^2$，
且 $E(\bar X)=\mu$、$D(\bar X)=\sigma^2/10$，从而
$E(\bar X^2)=\sigma^2/10+\mu^2$。故
$$
E\left(\sum_{i=1}^{10}X_i^2-10\bar X^2\right)
=10(\sigma^2+\mu^2)-10\left(\frac{\sigma^2}{10}+\mu^2\right)
=9\sigma^2=9\cdot3=27.
$$
等价地，$\sum_i X_i^2-10\bar X^2=\sum_i(X_i-\bar X)^2$，其期望为
$(10-1)\sigma^2=27$。

形式化中取任意具有二阶矩且方差为 $3$ 的总体测度 `ν`，
样本空间为乘积测度 `Measure.pi (fun _ : Fin 10 => ν)`。

答案：$27$。
-/

/-- 第 2-10 题：对任意方差为 $3$ 的总体，容量 $10$ 的独立同分布样本满足
$E\left(\sum_{i=1}^{10}X_i^2-10\bar X^2\right)=27$。 -/
abbrev p2_10_stmt : Prop :=
  ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
    MemLp (fun x : ℝ => x) 2 ν →
    variance (fun x : ℝ => x) ν = 3 →
    let P : Measure (Fin 10 → ℝ) := Measure.pi (fun _ : Fin 10 => ν)
    (∫ x : Fin 10 → ℝ, statistic210 x ∂P) = 27

end

end awesome_exams.ma212.final.y2020_spring.p2_10
