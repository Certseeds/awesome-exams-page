module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2025_fall.p2

@[expose] public section

/-!
# MA101a 2025 秋 期末 第 2 题（证明题）

原题面：设 $f(x)$ 在 $[a,b]$ 上连续、在 $(a,b)$ 内可导（注：原卷仅写作“设 $f(x) \in [a,b]$”），
且 $f(a) = f(b) = 0$，求证：$\exists \xi \in (a,b)$ s.t. $f'(\xi) = f(\xi)$。

题面“$f(x) \in [a,b]$”表述不完整，缺少对 $f$ 的连续与可导假设。
这里按标准 Rolle 中值定理题补全假设：$a < b$，$f$ 在 $[a,b]$ 上连续，
在 $(a,b)$ 内可导，且 $f(a)=f(b)=0$；结论为存在 $\xi\in(a,b)$ 使
$f'(\xi)=f(\xi)$。证明对 $g(x)=e^{-x}f(x)$ 使用 Rolle 定理。
-/

/-- 第 2 题命题（补全连续与可导假设的标准 Rolle 形式）：
设 $a<b$，$f$ 在 $[a,b]$ 上连续、在 $(a,b)$ 内可导，且 $f(a)=f(b)=0$，
则存在 $\xi\in(a,b)$ 使 $f'(\xi)=f(\xi)$。 -/
abbrev p2_stmt : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ),
    a < b →
    ContinuousOn f (Set.Icc a b) →
    DifferentiableOn ℝ f (Set.Ioo a b) →
    f a = 0 → f b = 0 →
    ∃ ξ ∈ Set.Ioo a b, deriv f ξ = f ξ

end

end awesome_exams.ma101a.final.y2025_fall.p2
