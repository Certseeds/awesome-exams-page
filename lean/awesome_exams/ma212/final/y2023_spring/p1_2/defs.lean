module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 选择题 1-2 的给定对象

题面给出的概率密度函数为
$$f(x)=\begin{cases}
\lambda^2 x e^{-\lambda x}, & x>0,\\
0, & x\le 0,
\end{cases}$$
其中 $\lambda$ 为常数。

`pdf12 lam` 是上述密度函数（把 $\lambda$ 记为 `lam`）；`measure12 lam`
是由该密度相对于勒贝格测度所定义的测度
$\mathrm{d}\mu=\mathrm{d}x\cdot f(x)$。当 $\lambda>0$ 时它是概率测度。
-/

/-- 题给密度函数 $f(x)$。 -/
noncomputable def pdf12 (lam x : ℝ) : ℝ :=
  if 0 < x then lam ^ 2 * x * Real.exp (-(lam * x)) else 0

/-- 由密度 `pdf12 lam` 定义的勒贝格测度（当 $\lambda>0$ 时为概率测度）。 -/
noncomputable def measure12 (lam : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (pdf12 lam x))

end

end awesome_exams.ma212.final.y2023_spring.p1_2
