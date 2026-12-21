module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p1_1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2024 春 期末 选择题 1-1 的给定对象

题面考察：当 $f_x,f_y$ 在 $P_0(x_0,y_0)$ 存在时，哪些结论必然成立。
这里用一元切片的可导性表述偏导数存在，并分别编码三个选项的普遍断言：

- `OptionA11`：偏导数存在蕴含 $f$ 在 $P_0$ 连续；
- `OptionB11`：偏导数存在蕴含 $f$ 在 $P_0$ 的二重极限存在；
- `OptionC11`：偏导数存在蕴含 $f$ 在 $P_0$ 沿所有单位方向的方向导数存在。

题目正确选项为 (D)，即以上三个断言均不必成立。
-/

/-- 偏导数 $f_x(p)$ 存在：第一个变元的一元切片在对应点可导。 -/
def partialXExists (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun x : ℝ => f (x, p.2)) p.1

/-- 偏导数 $f_y(p)$ 存在：第二个变元的一元切片在对应点可导。 -/
def partialYExists (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun y : ℝ => f (p.1, y)) p.2

/-- 选项 (A) 的普遍断言：两偏导数存在则 $f$ 在 $p$ 连续。 -/
def OptionA11 : Prop :=
  ∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
    partialXExists f p → partialYExists f p → ContinuousAt f p

/-- 选项 (B) 的普遍断言：两偏导数存在则 $f$ 在 $p$ 的二重极限存在。 -/
def OptionB11 : Prop :=
  ∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
    partialXExists f p → partialYExists f p →
      ∃ L : ℝ, Tendsto f (𝓝[≠] p) (𝓝 L)

/-- 单位方向 $v=(v_1,v_2)$，即 $v_1^2+v_2^2=1$。 -/
def IsUnitDir11 (v : ℝ × ℝ) : Prop :=
  v.1 ^ 2 + v.2 ^ 2 = 1

/-- 选项 (C) 的普遍断言：偏导数存在则所有方向导数存在。 -/
def OptionC11 : Prop :=
  ∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
    partialXExists f p → partialYExists f p →
      ∀ v : ℝ × ℝ, IsUnitDir11 v →
        DifferentiableAt ℝ (fun t : ℝ => f (p.1 + t * v.1, p.2 + t * v.2)) 0

end

end awesome_exams.ma127.final.y2024_spring.p1_1
