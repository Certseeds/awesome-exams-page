module

import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_4

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-4 的给定对象

原题面：随机变量 $X$ 服从参数为 $\lambda$ 的泊松分布，
且 $P\{X=4\}=P\{X=3\}$，求 $\lambda$。

独立核算与答案：$X\sim\mathrm{Poisson}(\lambda)$ 时
$$P\{X=k\}=e^{-\lambda}\frac{\lambda^k}{k!}.$$
由 $P\{X=4\}=P\{X=3\}$ 得
$$\frac{\lambda^4}{4!}=\frac{\lambda^3}{3!}
\iff \lambda^3(\lambda-4)=0.$$
对通常的参数范围 $\lambda>0$，解得 $\lambda=4$。

注：若允许退化参数 $\lambda=0$，则 $P(X=4)=P(X=3)=0$ 也成立，
但泊松分布的参数通常要求 $\lambda>0$，故命题中加上 $\lambda>0$。
-/

end

end awesome_exams.ma212.midterm.y2022_fall.p2_4
