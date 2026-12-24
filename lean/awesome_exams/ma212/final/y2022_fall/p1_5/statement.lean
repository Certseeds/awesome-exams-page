module

public import awesome_exams.ma212.final.y2022_fall.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p1_5

@[expose] public section

/-!
# MA212 2022 秋 期末 选择题 1-5

原题面：已知 $X\sim N(\mu_1,\sigma_1^2)$，$Y\sim N(\mu_2,\sigma_2^2)$，
为检验总体 $X$ 的方差是否大于 $Y$ 的方差，则应作假设（ ）。
- (A) $H_0:\sigma_1^2>\sigma_2^2;\ H_1:\sigma_1^2\le\sigma_2^2$
- (B) $H_0:\sigma_1^2\ge\sigma_2^2;\ H_1:\sigma_1^2<\sigma_2^2$
- (C) $H_0:\sigma_1^2<\sigma_2^2;\ H_1:\sigma_1^2\ge\sigma_2^2$
- (D) $H_0:\sigma_1^2\le\sigma_2^2;\ H_1:\sigma_1^2>\sigma_2^2$

独立分析与答案：待检验的断言 $\sigma_1^2>\sigma_2^2$ 应作为备择假设，
原假设为其否定 $\sigma_1^2\le\sigma_2^2$，因此正确选项为 **(D)**。

形式化约定：命题断言选项 D 的 $(H_0,H_1)$ 构成适合检验
“$\sigma_1^2>\sigma_2^2$” 的互补假设对，而 A、B、C 都不是。
-/

/-- 选择题 1-5（正确选项 D）：只有选项 D 的假设对将
$\sigma_1^2>\sigma_2^2$ 作为备择假设、其否定作为原假设。 -/
abbrev p1_5_stmt : Prop :=
  IsHypothesisPairForGreater hypD0 hypD1 ∧
    ¬ IsHypothesisPairForGreater hypA0 hypA1 ∧
    ¬ IsHypothesisPairForGreater hypB0 hypB1 ∧
    ¬ IsHypothesisPairForGreater hypC0 hypC1

end

end awesome_exams.ma212.final.y2022_fall.p1_5
