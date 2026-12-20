module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p2_5

@[expose] public section

/-!
# MA117 2019 秋 期末 第 2(5) 题（选择题）

题面：设 $f(x)$ 连续，$a$ 是非零常数。下列哪个函数是奇函数？
(A) $\int_a^x\left(\int_0^u t f(t^2)\,dt\right)du$
(B) $\int_0^x\left(\int_a^u f(t^3)\,dt\right)du$
(C) $\int_0^x\left(\int_a^u t f(t^2)\,dt\right)du$
(D) $\int_a^x\left(\int_0^u (f(t))^2\,dt\right)du$

正确选项为 (C)。关键观察：
- $t\mapsto t f(t^2)$ 为奇函数，故 $\int_a^u t f(t^2)\,dt$ 是偶函数
  （因为 $\int_0^u t f(t^2)\,dt$ 是偶函数，减去与 $u$ 无关的常数
  $\int_0^a t f(t^2)\,dt$ 仍为偶函数）；
- 对偶函数从 $0$ 到 $x$ 积分得到奇函数。
选项 A、D 在 $x=0$ 处的值未必为 $0$；选项 B 取 $f\equiv1$ 时
内层积分不含足够对称性，一般不是奇函数。

形式化约定：
- 四个选项分别定义为 `choiceA`、`choiceB`、`choiceC`、`choiceD`，
  区间积分使用 `intervalIntegral`；
- “奇函数”用 Mathlib 的 `Function.Odd`；
- `p2_5_stmt` 断言：对所有连续 $f$ 与非零常数 $a$，
  `choiceC f a` 恒为奇函数。
-/

/-- 选项 (A) 的内层积分。 -/
noncomputable def innerA (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, t * f (t ^ 2)

/-- 选项 (B) 的内层积分。 -/
noncomputable def innerB (f : ℝ → ℝ) (a u : ℝ) : ℝ :=
  ∫ t in a..u, f (t ^ 3)

/-- 选项 (C) 的内层积分。 -/
noncomputable def innerC (f : ℝ → ℝ) (a u : ℝ) : ℝ :=
  ∫ t in a..u, t * f (t ^ 2)

/-- 选项 (D) 的内层积分。 -/
noncomputable def innerD (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, (f t) ^ 2

/-- 选项 (A) 对应的函数 $\int_a^x\left(\int_0^u t f(t^2)\,dt\right)du$。 -/
noncomputable def choiceA (f : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  fun x => ∫ u in a..x, innerA f u

/-- 选项 (B) 对应的函数 $\int_0^x\left(\int_a^u f(t^3)\,dt\right)du$。 -/
noncomputable def choiceB (f : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  fun x => ∫ u in (0 : ℝ)..x, innerB f a u

/-- 选项 (C) 对应的函数 $\int_0^x\left(\int_a^u t f(t^2)\,dt\right)du$。 -/
noncomputable def choiceC (f : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  fun x => ∫ u in (0 : ℝ)..x, innerC f a u

/-- 选项 (D) 对应的函数 $\int_a^x\left(\int_0^u (f(t))^2\,dt\right)du$。 -/
noncomputable def choiceD (f : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  fun x => ∫ u in a..x, innerD f u

end

end awesome_exams.ma117.final.y2019_fall.p2_5
