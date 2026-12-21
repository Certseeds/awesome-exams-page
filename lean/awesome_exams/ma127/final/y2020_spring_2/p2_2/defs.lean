module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p2_2

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）2-2 的给定对象

极坐标曲线：
- $r=\frac12$ 表示直角坐标平面中的圆 $x^{2}+y^{2}=\frac14$；
- $r=\cos 2\theta$ 表示四叶玫瑰线，允许半径取负值，其直角坐标点集为
  $\{(\cos2\theta\cos\theta,\ \cos2\theta\sin\theta)\mid\theta\in\mathbb R\}$。
-/

/-- 极坐标曲线 $r=\frac12$ 对应的点集（圆 $x^2+y^2=\frac14$）。 -/
def polarCircle2 : Set (ℝ × ℝ) :=
  {(x, y) | x ^ 2 + y ^ 2 = (1 / 2 : ℝ) ^ 2}

/-- 极坐标曲线 $r=\cos 2\theta$ 的直角坐标点集。 -/
noncomputable def polarRose2 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ θ : ℝ,
    p = (Real.cos (2 * θ) * Real.cos θ,
         Real.cos (2 * θ) * Real.sin θ)}

end

end awesome_exams.ma127.final.y2020_spring_2.p2_2
