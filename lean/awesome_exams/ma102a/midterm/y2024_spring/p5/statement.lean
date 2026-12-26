module

public import awesome_exams.ma102a.midterm.y2024_spring.p5.defs
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p5

open MeasureTheory

@[expose] public section

/-!
# MA102a 2024 春 期中 第五大题：命题陈述

参考结果（主代理核验，并对 $0<a$、$0<b$ 成立）：
1. 体积：$V = \pi\int_a^{2a} y^2\,dx = \frac{\pi b^2}{a^2}\int_a^{2a}(x^2-a^2)\,dx
   = \frac{4}{3}\pi a b^2$。
2. 旋转面（侧）面积：`surfPrim` 求导得 $\frac{d}{dx}\text{surfPrim}(x)
   = \sqrt{(a^2+b^2)x^2-a^4}$（在 $x\ge a>0$ 上被积根式与对数真数均为正），
   故由微积分基本定理及常数因子提出：
   `surfAreaInt a b = (2 * Real.pi * b / a ^ 2) * (surfPrim a b (2*a) - surfPrim a b a)`。
   注意：`surfPrim` 仅为根式原函数，面积等式右端必须乘 $\frac{2\pi b}{a^2}$。
   等价对数闭式参考（令 $k=\sqrt{a^2+b^2}$，供核对参考，无需直接硬证此变形）：
   $S = \pi\left(2b\sqrt{3a^2+4b^2} - b^2
   - \frac{a^2b}{k}\ln\frac{2k+\sqrt{3a^2+4b^2}}{k+b}\right)$。
   数值核验：$a=b=1$ 时 $S \approx 11.6635286886$；$a=2,b=3$ 时 $S \approx 94.3618130807$。
-/

/-- 第五题体积命题：$0<a$、$0<b$ 时旋转体三维 Lebesgue 体积为 $\frac{4}{3}\pi a b^2$。 -/
abbrev p5_1_stmt : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    MeasureTheory.volume (revolveX (region5 a b)) =
      ENNReal.ofReal (4 * Real.pi * a * b ^ 2 / 3)

/-- 第五题旋转面面积命题：化简面积积分等于常数因子 $\frac{2\pi b}{a^2}$
乘原函数 `surfPrim` 在端点 $2a$ 与 $a$ 处的差。 -/
abbrev p5_2_stmt : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    surfAreaInt a b =
      (2 * Real.pi * b / a ^ 2) * (surfPrim a b (2 * a) - surfPrim a b a)

/-- 体积命题别名。 -/
abbrev p5_vol_stmt : Prop := p5_1_stmt

/-- 表面积命题别名。 -/
abbrev p5_surf_stmt : Prop := p5_2_stmt

/-- 第五题总命题：体积与旋转面面积的合取。 -/
abbrev p5_stmt : Prop :=
  p5_1_stmt ∧ p5_2_stmt

end

end awesome_exams.ma102a.midterm.y2024_spring.p5
