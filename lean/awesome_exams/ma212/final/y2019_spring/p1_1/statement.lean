module

public import awesome_exams.ma212.final.y2019_spring.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p1_1

open MeasureTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2019 春 期末 选择题 1-1

原题面：设随机变量 $X\sim N(\mu_1,\sigma_1^2)$，
$Y\sim N(\mu_2,\sigma_2^2)$，且有
$$P(|X-\mu_1|<1)>P(|Y-\mu_2|<1),$$
则
(A) $\sigma_1>\sigma_2$；
(B) $\sigma_1<\sigma_2$；
(C) $\mu_1<\mu_2$；
(D) $\mu_1>\mu_2$。

独立计算与答案：**（B）**。

设 $X=\mu_1+\sigma_1 Z_1$、$Y=\mu_2+\sigma_2 Z_2$，其中 $Z_1,Z_2\sim N(0,1)$。
当 $\sigma>0$ 时
$$P(|X-\mu|<1)=P(|Z|<1/\sigma)=2\Phi(1/\sigma)-1,$$
其中 $\Phi$ 为标准正态分布函数；该量关于 $\sigma$ 严格递减
（$\Phi$ 严格递增），且与 $\mu$ 无关。当 $\sigma=0$ 时该概率为 $1$。
因此
$$P(|X-\mu_1|<1)>P(|Y-\mu_2|<1)
  \iff \sigma_1<\sigma_2.$$
故正确选项为 (B)。

形式化命题 `p1_1_stmt` 直接断言：对任意实数 $\mu_1,\mu_2$ 与
非负实数 $\sigma_1,\sigma_2$，若 $P(|X-\mu_1|<1)>P(|Y-\mu_2|<1)$，
则 $\sigma_1<\sigma_2$（不涉及参数 $\mu_1,\mu_2$ 的大小，排除 (C)(D)）。
-/

/-- 第 1-1 题：若 $P(|X-\mu_1|<1)>P(|Y-\mu_2|<1)$，则 $\sigma_1<\sigma_2$
（对应选项 (B)）。 -/
abbrev p1_1_stmt : Prop :=
  ∀ (μ1 μ2 : ℝ) (σ1 σ2 : ℝ≥0),
    probWithinOne μ1 σ1 > probWithinOne μ2 σ2 → σ1 < σ2

end

end awesome_exams.ma212.final.y2019_spring.p1_1
