module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p1_5

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2025 春 期末 选择题 1-5 的给定对象

题面考察二元函数 $f$ 在点 $(x_0,y_0)$ 处四条性质的蕴含关系：

1. $f$ 在点连续；
2. 偏导数在点连续（偏导数在该点附近存在，且两个偏导数函数在该点连续）；
3. $f$ 在该点可微；
4. 偏导数在该点存在。

各选项编码为相应两条蕴含关系的合取：
(A) $2\Rightarrow3\Rightarrow1$，(B) $3\Rightarrow2\Rightarrow1$，
(C) $3\Rightarrow4\Rightarrow1$，(D) $3\Rightarrow1\Rightarrow4$。
-/

/-- 偏导数 $f_x(p)$ 存在：第一变元切片在对应点可微。 -/
def partialXExists15 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun x : ℝ => f (x, p.2)) p.1

/-- 偏导数 $f_y(p)$ 存在：第二变元切片在对应点可微。 -/
def partialYExists15 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun y : ℝ => f (p.1, y)) p.2

/-- 性质 4：两个偏导数在 $p$ 处均存在。 -/
def partialsExist15 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  partialXExists15 f p ∧ partialYExists15 f p

/-- 偏导数函数 $f_x:\mathbb R^2\to\mathbb R$。 -/
noncomputable def partialXFun15 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x : ℝ => f (x, p.2)) p.1

/-- 偏导数函数 $f_y:\mathbb R^2\to\mathbb R$。 -/
noncomputable def partialYFun15 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y : ℝ => f (p.1, y)) p.2

/-- 性质 2：两个偏导数在 $p$ 附近存在，且作为函数在 $p$ 连续。 -/
def partialsContinuous15 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  partialsExist15 f p ∧
    (∀ᶠ q in 𝓝 p, partialsExist15 f q) ∧
      ContinuousAt (partialXFun15 f) p ∧
        ContinuousAt (partialYFun15 f) p

/-- 选项 (A)：$2\Rightarrow3\Rightarrow1$。 -/
def OptionA15 : Prop :=
  (∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      partialsContinuous15 f p → DifferentiableAt ℝ f p) ∧
    (∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      DifferentiableAt ℝ f p → ContinuousAt f p)

/-- 选项 (B)：$3\Rightarrow2\Rightarrow1$。 -/
def OptionB15 : Prop :=
  (∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      DifferentiableAt ℝ f p → partialsContinuous15 f p) ∧
    (∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      partialsContinuous15 f p → ContinuousAt f p)

/-- 选项 (C)：$3\Rightarrow4\Rightarrow1$。 -/
def OptionC15 : Prop :=
  (∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      DifferentiableAt ℝ f p → partialsExist15 f p) ∧
    (∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      partialsExist15 f p → ContinuousAt f p)

/-- 选项 (D)：$3\Rightarrow1\Rightarrow4$。 -/
def OptionD15 : Prop :=
  (∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      DifferentiableAt ℝ f p → ContinuousAt f p) ∧
    (∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      ContinuousAt f p → partialsExist15 f p)

end

end awesome_exams.ma127.final.y2025_spring.p1_5
