module

public import awesome_exams.ma117.final.y2019_fall.p2_3.defs -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p2_3

open Filter
open scoped Topology

@[expose] public section

/-!
# 第 2(3) 题（选择题，正确选项 D）

题面：若 $\lim_{x\to0^+}f(x)=a$，$\lim_{x\to0^-}f(x)=b$，则
$\lim_{x\to0^-}(f(x-\sin x)+2f(x^2+x))=3b$（选项 D）。
-/

/-- 第 2(3) 题命题：左极限结论为 $3b$（选项 D）。 -/
abbrev p2_3_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ),
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 a) →
    Tendsto f (𝓝[<] (0 : ℝ)) (𝓝 b) →
    Tendsto (fun x : ℝ => f (x - Real.sin x) + 2 * f (x ^ 2 + x))
      (𝓝[<] (0 : ℝ)) (𝓝 (3 * b))

end

end awesome_exams.ma117.final.y2019_fall.p2_3
