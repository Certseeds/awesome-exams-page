module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p2_5

@[expose] public section

/-!
# MA127 2025 春 期末 填空题 2-5 的给定对象

题面：若微分形式
$$\frac{(x+ay)\,dx+y\,dy}{(x+y)^2}$$
是某个函数的全微分，求 $a$。

这里 `P25 a`、`Q25` 分别为 $dx$、$dy$ 的系数，定义域为
`domain25 = {p | p.1 + p.2 ≠ 0}`。全微分存在性按常规分析口径理解为：
存在该定义域上的 $C^2$ 函数 $u$ 使 $\nabla u=(P,Q)$
（题面默认函数光滑；在此正则性下，闭性条件
$\partial P/\partial y=\partial Q/\partial x$ 与存在势函数等价，
亦符合教材中“全微分”的充要条件）。
-/

/-- 微分形式的定义域 $\{(x,y)\mid x+y\ne0\}$。 -/
def domain25 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 + p.2 ≠ 0}

/-- $dx$ 的系数 $P(x,y)=\dfrac{x+ay}{(x+y)^2}$。 -/
noncomputable def P25 (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 + a * p.2) / (p.1 + p.2) ^ 2

/-- $dy$ 的系数 $Q(x,y)=\dfrac{y}{(x+y)^2}$。 -/
noncomputable def Q25 (p : ℝ × ℝ) : ℝ :=
  p.2 / (p.1 + p.2) ^ 2

/-- 二元函数对第一个变元的偏导数（一元切片求导）。 -/
noncomputable def partialX25 (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x : ℝ => u (x, p.2)) p.1

/-- 二元函数对第二个变元的偏导数（一元切片求导）。 -/
noncomputable def partialY25 (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y : ℝ => u (p.1, y)) p.2

/-- $\dfrac{(x+ay)\,dx+y\,dy}{(x+y)^2}$ 在 `domain25` 上是某个 $C^2$ 函数的全微分。 -/
def IsTotalDifferential25 (a : ℝ) : Prop :=
  ∃ u : ℝ × ℝ → ℝ,
    ContDiffOn ℝ 2 u domain25 ∧
      ∀ p ∈ domain25,
        partialX25 u p = P25 a p ∧ partialY25 u p = Q25 p

end

end awesome_exams.ma127.final.y2025_spring.p2_5
