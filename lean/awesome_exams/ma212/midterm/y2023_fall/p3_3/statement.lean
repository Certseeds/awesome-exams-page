module

public import awesome_exams.ma212.midterm.y2023_fall.p3_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 解答题 3-3

原题面：设 $X\sim N(5,25)$。
(1) 计算 $P(3<X<7)$；
(2) 求 $x$ 使 $P(X>x)=0.39$；
(3) 求 $Y=e^X$ 的取值范围与密度函数。
题面附表给出 $\Phi(0.4)=0.66$、$\Phi(0.28)=0.61$ 等近似值。

独立核算与答案：
(1) $P(3<X<7)=2\Phi(0.4)-1$；按表值 $\Phi(0.4)=0.66$ 得 $0.32$。
(2) $P(X>x)=0.39\iff\Phi((x-5)/5)=0.61$；按表值
$\Phi(0.28)=0.61$ 得 $x=6.4$。
(3) $Y$ 取值于 $(0,\infty)$，密度为
$\frac{1}{5y\sqrt{2\pi}}\exp(-(\ln y-5)^2/50)$（$y>0$）。
注：附表值为近似值，精确值分别为约 $0.31084$ 与 $x\approx6.3966$；
故涉及表值的结论以前提条件形式陈述。
-/

/-- 解答题 3-3(1)：标准化恒等式 $P(3<X<7)=2\Phi(0.4)-1$；
若按附表取 $\Phi(0.4)=0.66$，则得 $P=0.32=8/25$。 -/
abbrev p3_3_1_stmt : Prop :=
  normalX33.real (Set.Ioo (3 : ℝ) 7) = 2 * Phi33 (2 / 5) - 1 ∧
  (Phi33 (2 / 5) = 33 / 50 →
    normalX33.real (Set.Ioo (3 : ℝ) 7) = 8 / 25)

/-- 解答题 3-3(2)：精确关系
$P(X>x)=0.39\iff\Phi((x-5)/5)=0.61$；若按附表取 $\Phi(0.28)=0.61$，
则 $x=6.4$ 满足 $P(X>x)=0.39$ 且为该条件下唯一解。 -/
abbrev p3_3_2_stmt : Prop :=
  (∀ x : ℝ, normalX33.real (Set.Ioi x) = 39 / 100 ↔
    Phi33 ((x - 5) / 5) = 61 / 100) ∧
  (Phi33 (7 / 25) = 61 / 100 →
    normalX33.real (Set.Ioi (32 / 5)) = 39 / 100) ∧
  (Phi33 (7 / 25) = 61 / 100 →
    ∀ x : ℝ, normalX33.real (Set.Ioi x) = 39 / 100 → x = 32 / 5)

/-- 解答题 3-3(3)：$Y=e^X$ 的分布支撑于 $(0,\infty)$，
密度为 $1/(5y\sqrt{2\pi})\exp(-(\ln y-5)^2/50)$（$y>0$）。 -/
abbrev p3_3_3_stmt : Prop :=
  IsProbabilityMeasure lawY33 ∧
  lawY33.real (Set.Ioi (0 : ℝ)) = 1 ∧
  lawY33.real (Set.Iic (0 : ℝ)) = 0 ∧
  lawY33 = volume.withDensity (fun y : ℝ => ENNReal.ofReal (pdfY33 y)) ∧
  (∀ y : ℝ, 0 < y →
    pdfY33 y = 1 / (5 * y * Real.sqrt (2 * Real.pi)) *
      Real.exp (-((Real.log y - 5) ^ 2) / 50))

/-- 解答题 3-3 三个小问的合取。 -/
abbrev p3_3_stmt : Prop := p3_3_1_stmt ∧ p3_3_2_stmt ∧ p3_3_3_stmt

end

end awesome_exams.ma212.midterm.y2023_fall.p3_3
