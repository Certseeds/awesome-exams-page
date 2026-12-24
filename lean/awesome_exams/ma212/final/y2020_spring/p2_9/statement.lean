module

public import awesome_exams.ma212.final.y2020_spring.p2_9.defs
public import Mathlib.Probability.Moments.Variance

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_9

@[expose] public section

open MeasureTheory ProbabilityTheory

/-!
# MA212 2020 春 期末 填空题 2-9

原题面：设 $X_1,X_2,\cdots,X_{20}$ 为来自于均匀分布总体 $U(-1,1)$ 的
一组独立同分布容量为 $20$ 的样本，记
$\bar X=\frac1{20}\sum_{i=1}^{20}X_i$，那么 $D(3\bar X)=$ $\underline{\quad\quad\quad}$。

独立核算：
$U(-1,1)$ 的方差为
$\operatorname{Var}(X_i)=\frac{(1-(-1))^2}{12}=\frac{4}{12}=\frac13$。
由独立同分布，
$\operatorname{Var}(\bar X)=\frac1{20}\operatorname{Var}(X_1)=\frac1{60}$。
故
$$
D(3\bar X)=3^2D(\bar X)=9\cdot\frac1{60}=\frac3{20}.
$$

答案：$\dfrac3{20}$。
-/

/-- 第 2-9 题：题设均匀分布样本的样本均值满足 $D(3\bar X)=3/20$。 -/
abbrev p2_9_stmt : Prop :=
  IsProbabilityMeasure uniformMeasure29 ∧
    variance (fun x : Fin 20 → ℝ => 3 * sampleMean29 x) productUniform29 =
      3 / 20

end

end awesome_exams.ma212.final.y2020_spring.p2_9
