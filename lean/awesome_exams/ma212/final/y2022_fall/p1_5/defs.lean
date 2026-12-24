module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p1_5

@[expose] public section

/-!
# MA212 2022 秋 期末 选择题 1-5 的给定概念

原题面：已知 $X\sim N(\mu_1,\sigma_1^2)$，$Y\sim N(\mu_2,\sigma_2^2)$，
为检验总体 $X$ 的方差是否大于 $Y$ 的方差，则应作假设（ ）。
选项：
- (A) $H_0:\sigma_1^2>\sigma_2^2;\ H_1:\sigma_1^2\le\sigma_2^2$
- (B) $H_0:\sigma_1^2\ge\sigma_2^2;\ H_1:\sigma_1^2<\sigma_2^2$
- (C) $H_0:\sigma_1^2<\sigma_2^2;\ H_1:\sigma_1^2\ge\sigma_2^2$
- (D) $H_0:\sigma_1^2\le\sigma_2^2;\ H_1:\sigma_1^2>\sigma_2^2$

分析与答案：要检验的断言（“$X$ 的方差大于 $Y$ 的方差”）应置于备择假设，
原假设为其否定，即 $H_0:\sigma_1^2\le\sigma_2^2$，$H_1:\sigma_1^2>\sigma_2^2$，
故正确选项为 **D**。

形式化约定：把每个选项的 $(H_0,H_1)$ 写成关于两个方差值 `v1 v2` 的谓词，
并定义谓词 `IsHypothesisPairForGreater` 表示“$H_0$ 与 $H_1$ 互补，且 $H_1$
恰为 $v_1>v_2$（即 $v_2<v_1$）”。命题断言选项 D 满足该谓词，而 A、B、C 均不满足。
-/

/-- 选项 A 的原假设 $H_0:\sigma_1^2>\sigma_2^2$。 -/
def hypA0 (v1 v2 : ℝ) : Prop := v1 > v2

/-- 选项 A 的备择假设 $H_1:\sigma_1^2\le\sigma_2^2$。 -/
def hypA1 (v1 v2 : ℝ) : Prop := v1 ≤ v2

/-- 选项 B 的原假设 $H_0:\sigma_1^2\ge\sigma_2^2$。 -/
def hypB0 (v1 v2 : ℝ) : Prop := v1 ≥ v2

/-- 选项 B 的备择假设 $H_1:\sigma_1^2<\sigma_2^2$。 -/
def hypB1 (v1 v2 : ℝ) : Prop := v1 < v2

/-- 选项 C 的原假设 $H_0:\sigma_1^2<\sigma_2^2$。 -/
def hypC0 (v1 v2 : ℝ) : Prop := v1 < v2

/-- 选项 C 的备择假设 $H_1:\sigma_1^2\ge\sigma_2^2$。 -/
def hypC1 (v1 v2 : ℝ) : Prop := v1 ≥ v2

/-- 选项 D 的原假设 $H_0:\sigma_1^2\le\sigma_2^2$。 -/
def hypD0 (v1 v2 : ℝ) : Prop := v1 ≤ v2

/-- 选项 D 的备择假设 $H_1:\sigma_1^2>\sigma_2^2$。 -/
def hypD1 (v1 v2 : ℝ) : Prop := v1 > v2

/-- 一对假设 $(H_0,H_1)$ 适合检验“$X$ 的方差大于 $Y$ 的方差”：
两假设互补，且备择假设恰为 $\sigma_1^2>\sigma_2^2$。 -/
def IsHypothesisPairForGreater (H0 H1 : ℝ → ℝ → Prop) : Prop :=
  (∀ v1 v2 : ℝ, H0 v1 v2 ↔ ¬ H1 v1 v2) ∧
  (∀ v1 v2 : ℝ, H1 v1 v2 ↔ v2 < v1)

end

end awesome_exams.ma212.final.y2022_fall.p1_5
