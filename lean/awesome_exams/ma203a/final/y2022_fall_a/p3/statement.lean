module

public import awesome_exams.ma203a.final.y2022_fall_a.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p3

@[expose] public section

/-- 第三大题主命题：对一切 $x \in [0, 2]$（含端点 $x=0$ 与 $x=2$，对应 $|1-x| \le 1$），
幂级数 $\sum_{n=1}^{\infty} \mathrm{coeff}_n (1-x)^n$ 收敛且其和等于
$f(x) = x^{1/2} - 2x^{3/2} + x^{5/2}$（即 $\sqrt{x}(1-x)^2$）。 -/
abbrev p3_stmt : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 2,
    Summable (fun n : ℕ => coeff n * (1 - x) ^ n) ∧
      HasSum (fun n : ℕ => coeff n * (1 - x) ^ n) (f x)

/-- 第三大题收敛区间命题：该幂级数（在 $\mathbb{R}$ 中的收敛点集）恰好为闭区间 $[0, 2]$，
即当且仅当 $|1-x| \le 1$ 时级数收敛，当 $x < 0$ 或 $x > 2$ 时级数发散。
注：对实数项幂级数，`Summable` 对应绝对收敛；本命题同时断言级数收敛点集恰为 $[0, 2]$，
区间外由通项不趋于零同样发散（普通条件收敛也不成立），并非仅否定绝对收敛。 -/
abbrev p3_interval_stmt : Prop :=
  ∀ x : ℝ, Summable (fun n : ℕ => coeff n * (1 - x) ^ n) ↔ x ∈ Set.Icc (0 : ℝ) 2

end

end awesome_exams.ma203a.final.y2022_fall_a.p3
