module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p1_2

@[expose] public section

/-!
# MA127 2025 春 期末 选择题 1-2 的给定对象

题面：设 $f(x,y)$ 在全平面有定义，且处处满足 $f_x(x,y)<0$、$f_y(x,y)>0$。
偏导数由一元切片导数定义。四个选项分别断言某个点对的大小关系条件
在所有满足符号条件的 $f$ 与所有点上必然推出 $f(x_1,y_1)<f(x_2,y_2)$。
-/

/-- 偏导数 $f_x(p)$（第一变元切片求导）。 -/
noncomputable def partialX12 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x : ℝ => f (x, p.2)) p.1

/-- 偏导数 $f_y(p)$（第二变元切片求导）。 -/
noncomputable def partialY12 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y : ℝ => f (p.1, y)) p.2

/-- 题设符号条件：全平面上 $f_x<0$ 且 $f_y>0$。 -/
def HasSigns12 (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ p : ℝ × ℝ, partialX12 f p < 0 ∧ 0 < partialY12 f p

/-- 选项 (A)：$x_1<x_2,\ y_1<y_2$ 时必有 $f(x_1,y_1)<f(x_2,y_2)$。 -/
def OptionA12 : Prop :=
  ∀ (f : ℝ × ℝ → ℝ), HasSigns12 f →
    ∀ x1 y1 x2 y2 : ℝ, x1 < x2 → y1 < y2 →
      f (x1, y1) < f (x2, y2)

/-- 选项 (B)：$x_1<x_2,\ y_1>y_2$ 时必有 $f(x_1,y_1)<f(x_2,y_2)$。 -/
def OptionB12 : Prop :=
  ∀ (f : ℝ × ℝ → ℝ), HasSigns12 f →
    ∀ x1 y1 x2 y2 : ℝ, x1 < x2 → y2 < y1 →
      f (x1, y1) < f (x2, y2)

/-- 选项 (C)：$x_1>x_2,\ y_1<y_2$ 时必有 $f(x_1,y_1)<f(x_2,y_2)$。 -/
def OptionC12 : Prop :=
  ∀ (f : ℝ × ℝ → ℝ), HasSigns12 f →
    ∀ x1 y1 x2 y2 : ℝ, x2 < x1 → y1 < y2 →
      f (x1, y1) < f (x2, y2)

/-- 选项 (D)：$x_1>x_2,\ y_1>y_2$ 时必有 $f(x_1,y_1)<f(x_2,y_2)$。 -/
def OptionD12 : Prop :=
  ∀ (f : ℝ × ℝ → ℝ), HasSigns12 f →
    ∀ x1 y1 x2 y2 : ℝ, x2 < x1 → y2 < y1 →
      f (x1, y1) < f (x2, y2)

end

end awesome_exams.ma127.final.y2025_spring.p1_2
