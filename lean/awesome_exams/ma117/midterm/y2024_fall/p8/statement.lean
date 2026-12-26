module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p8

@[expose] public section

/-!
# 2024 秋 MA117 期中 第八大题

题面：设 `f` 在 `[0, ∞)` 连续、在 `(0, ∞)` 可导，`f(0) = 0`，
且 `f'` 在 `(0, ∞)` 上递增。证明 `f(x)/x` 在 `(0, ∞)` 上也递增。

证明要点：对 `0 < a < b`，
- 在 `[0, a]` 上用 MVT 得 `f(a)/a = f'(c)`，`c ∈ (0, a)`；
- 在 `[a, b]` 上用 MVT 得 `f(b) - f(a) = (b - a) f'(d)`，`d ∈ (a, b)`；
于是 `f(b)/b = [a f'(c) + (b - a) f'(d)] / b > f'(c) = f(a)/a`
（因 `c < a < d` 且 `f'` 严格递增）。

建模要点：题面 "increasing" 采用严格递增版本 `StrictMonoOn`
（前提与结论同为严格；若前提改为 `MonotoneOn`，结论 `MonotoneOn` 同理成立，
非严格版本弱于此处命题）。定义域写为 `Set.Ioi 0`。
-/

/-- 第八大题：`f'` 严格递增且 `f(0) = 0` 时 `f(x)/x` 在 `(0, ∞)` 上严格递增。 -/
abbrev p8_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    ContinuousOn f (Set.Ici (0 : ℝ)) →
    (∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x) →
    f 0 = 0 →
    StrictMonoOn (deriv f) (Set.Ioi (0 : ℝ)) →
    StrictMonoOn (fun x : ℝ => f x / x) (Set.Ioi (0 : ℝ))

end

end awesome_exams.ma117.midterm.y2024_fall.p8
