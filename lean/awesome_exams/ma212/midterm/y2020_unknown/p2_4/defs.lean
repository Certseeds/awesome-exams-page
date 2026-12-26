module

public import Mathlib.Probability.Distributions.Exponential

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-4 的给定对象

题面：设随机变量 $X,Y$ 相互独立且都服从指数分布 $\mathrm{EXP}(\lambda)$，
密度 $f(x)=\lambda e^{-\lambda x}\ (x>0)$，则 $\min(X,Y)$ 的分布及参数为
$\underline{\quad\quad\quad}$。

答案：$\min(X,Y)\sim\mathrm{EXP}(2\lambda)$。由独立性与指数分布的尾部公式，
对 $t\ge0$
$$P(\min(X,Y)>t)=P(X>t)P(Y>t)=e^{-\lambda t}\cdot e^{-\lambda t}
=e^{-2\lambda t},$$
故最小值仍服从指数分布，参数为 $2\lambda$。
-/

/-- 独立同分布 $\mathrm{EXP}(\lambda)$ 的 $(X,Y)$ 联合测度。 -/
noncomputable def expPair24 (lam : ℝ) : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.expMeasure lam).prod (ProbabilityTheory.expMeasure lam)

/-- $\min(X,Y)$ 的分布测度（对 $(x,y)\mapsto\min(x,y)$ 的推前）。 -/
noncomputable def minLaw24 (lam : ℝ) : Measure ℝ :=
  (expPair24 lam).map (fun p : ℝ × ℝ => min p.1 p.2)

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_4
