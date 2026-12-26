module

public import awesome_exams.ma127.midterm.y2025_spring.p1_3.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p1_3

@[expose] public section

/-!
# MA127 2025 春 期中 选择题 1-3

原题面：设 $\mathbf r(t)=(e^t\cos t)\,\mathbf i+(e^t\sin t)\,\mathbf j$，
$t\in(-\infty,+\infty)$。则在其任意一点处 $\mathbf r'(t)$ 与
$\mathbf r(t)$ 之间的夹角为
(A) $\pi/4$；(B) $\pi/2$；(C) $3\pi/4$；(D) 以上都不对。

答案：**(A) $\pi/4$**（无答案文件，主代理演算核定）。
$\mathbf r\cdot\mathbf r'=e^{2t}$，$|\mathbf r|=e^t$，
$|\mathbf r'|=\sqrt2\,e^t$，夹角余弦为 $1/\sqrt2=\cos(\pi/4)$。

形式化约定：
- `r13`,`eNorm2` 见 `defs.lean`；
- 夹角余弦用欧氏内积 `∑ i, r13 t i * (deriv r13 t) i` 除以
  两向量的欧氏范数 `eNorm2` 表示；命题断言其对一切 $t$ 等于
  $\cos(\pi/4)$（避免使用 sup 范数）。
-/

/-- 第 1-3 题（正确选项 A）：曲线在任意点处
$\mathbf r'(t)$ 与 $\mathbf r(t)$ 夹角的余弦为 $\cos(\pi/4)$。 -/
abbrev p1_3_stmt : Prop :=
  ∀ t : ℝ,
    (∑ i : Fin 2, r13 t i * (deriv r13 t) i) /
        (eNorm2 (r13 t) * eNorm2 (deriv r13 t)) =
      Real.cos (Real.pi / 4)

end

end awesome_exams.ma127.midterm.y2025_spring.p1_3
