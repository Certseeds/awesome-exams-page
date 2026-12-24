module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p1_5

@[expose] public section

/-!
# MA212 2022 春 期末 选择题 1-5 的给定概念

题面：已知两个相互独立的随机变量的分布是
$X\sim N(\mu_1,\sigma_1^2)$，$Y\sim N(\mu_2,\sigma_2^2)$，
为检验总体 $X$ 的均值大于总体 $Y$ 的均值，则应做检验假设是( )
- (A) $H_0:\mu_1>\mu_2;\ H_1:\mu_1\le\mu_2$；
- (B) $H_0:\mu_1\ge\mu_2;\ H_1:\mu_1<\mu_2$；
- (C) $H_0:\mu_1<\mu_2;\ H_1:\mu_1\ge\mu_2$；
- (D) $H_0:\mu_1\le\mu_2;\ H_1:\mu_1>\mu_2$。

要检验的断言（“总体 $X$ 的均值大于总体 $Y$ 的均值”）应置于备择假设，
原假设为其否定；据此把每个选项的 $(H_0,H_1)$ 写成关于均值 `m1 m2` 的谓词，
并用 `IsHypothesisPairForGreater` 刻画“$H_0$ 与 $H_1$ 互补且 $H_1$ 恰为 $m_1>m_2$”。
-/

/-- 选项 A 的原假设 $H_0:\mu_1>\mu_2$。 -/
def hypA0 (m1 m2 : ℝ) : Prop := m1 > m2

/-- 选项 A 的备择假设 $H_1:\mu_1\le\mu_2$。 -/
def hypA1 (m1 m2 : ℝ) : Prop := m1 ≤ m2

/-- 选项 B 的原假设 $H_0:\mu_1\ge\mu_2$。 -/
def hypB0 (m1 m2 : ℝ) : Prop := m1 ≥ m2

/-- 选项 B 的备择假设 $H_1:\mu_1<\mu_2$。 -/
def hypB1 (m1 m2 : ℝ) : Prop := m1 < m2

/-- 选项 C 的原假设 $H_0:\mu_1<\mu_2$。 -/
def hypC0 (m1 m2 : ℝ) : Prop := m1 < m2

/-- 选项 C 的备择假设 $H_1:\mu_1\ge\mu_2$。 -/
def hypC1 (m1 m2 : ℝ) : Prop := m1 ≥ m2

/-- 选项 D 的原假设 $H_0:\mu_1\le\mu_2$。 -/
def hypD0 (m1 m2 : ℝ) : Prop := m1 ≤ m2

/-- 选项 D 的备择假设 $H_1:\mu_1>\mu_2$。 -/
def hypD1 (m1 m2 : ℝ) : Prop := m1 > m2

/-- 一对假设 $(H_0,H_1)$ 适合检验“均值 $\mu_1$ 大于 $\mu_2$”：
两假设互补，且备择假设恰为 $\mu_1>\mu_2$。 -/
def IsHypothesisPairForGreater (H0 H1 : ℝ → ℝ → Prop) : Prop :=
  (∀ m1 m2 : ℝ, H0 m1 m2 ↔ ¬ H1 m1 m2) ∧
  (∀ m1 m2 : ℝ, H1 m1 m2 ↔ m1 > m2)

end

end awesome_exams.ma212.final.y2022_spring.p1_5
