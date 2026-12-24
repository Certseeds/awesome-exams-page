module

public import awesome_exams.ma212.final.y2022_spring.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p1_5

@[expose] public section

/-!
# MA212 2022 春 期末 选择题 1-5

题面：已知两个相互独立的随机变量的分布是
$X\sim N(\mu_1,\sigma_1^2)$，$Y\sim N(\mu_2,\sigma_2^2)$，
为检验总体 $X$ 的均值大于总体 $Y$ 的均值，则应做检验假设是( )
- (A) $H_0:\mu_1>\mu_2;\ H_1:\mu_1\le\mu_2$；
- (B) $H_0:\mu_1\ge\mu_2;\ H_1:\mu_1<\mu_2$；
- (C) $H_0:\mu_1<\mu_2;\ H_1:\mu_1\ge\mu_2$；
- (D) $H_0:\mu_1\le\mu_2;\ H_1:\mu_1>\mu_2$。

独立分析：待检验的断言 $\mu_1>\mu_2$ 应作为备择假设，
原假设为其否定 $\mu_1\le\mu_2$，故正确选项为 (D)。
-/

/-- 1-5 题：只有选项 D 的假设对将 $\mu_1>\mu_2$ 作为备择假设、
其否定 $\mu_1\le\mu_2$ 作为原假设。 -/
abbrev p1_5_stmt : Prop :=
  IsHypothesisPairForGreater hypD0 hypD1 ∧
    ¬ IsHypothesisPairForGreater hypA0 hypA1 ∧
    ¬ IsHypothesisPairForGreater hypB0 hypB1 ∧
    ¬ IsHypothesisPairForGreater hypC0 hypC1

end

end awesome_exams.ma212.final.y2022_spring.p1_5
