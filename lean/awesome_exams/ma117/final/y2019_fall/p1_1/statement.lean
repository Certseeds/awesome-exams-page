module

public import awesome_exams.ma117.final.y2019_fall.p1_1.defs -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p1_1

@[expose] public section

/-!
# 第 1(1) 题（判断题，结论为真）

原陈述：若 $k>0$，则当 $x$ 充分大时
$$(\ln x)^{100}<x^{0.0001}<2^{kx}.$$
该命题为真（对数幂的增长慢于任意正幂，正幂慢于底数大于 $1$ 的指数函数）。
形式化为：对任意 $k>0$，存在 $X>0$，使所有 $x>X$ 同时满足两个不等式。
-/

/-- 第 1(1) 题命题：对任意 \(k>0\)，充分大 \(x\) 满足
\((\ln x)^{100}<x^{0.0001}<2^{kx}\)。 -/
abbrev p1_1_stmt : Prop :=
  ∀ k : ℝ, 0 < k →
    ∃ X : ℝ, 0 < X ∧ ∀ x : ℝ, X < x →
      (Real.log x) ^ 100 < Real.rpow x (0.0001 : ℝ) ∧
        Real.rpow x (0.0001 : ℝ) < Real.rpow (2 : ℝ) (k * x)

end

end awesome_exams.ma117.final.y2019_fall.p1_1
