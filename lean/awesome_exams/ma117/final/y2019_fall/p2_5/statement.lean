module

public import awesome_exams.ma117.final.y2019_fall.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p2_5

@[expose] public section

/-!
# 第 2(5) 题（选择题，正确选项 C）

题面：设 $f$ 连续、$a\ne0$，四个选项中的哪一个函数恒为奇函数？
正确选项为 (C)，即
$$F(x)=\int_0^x\left(\int_a^u t f(t^2)\,dt\right)du.$$
本命题断言：选项 (C) 对所有连续 $f$ 与非零 $a$ 恒为奇函数，
而选项 (A)、(B)、(D) 均不恒为奇函数。
-/

/-- 第 2(5) 题命题：选项 (C) 对所有连续 $f$ 和非零 $a$ 恒为奇函数，
选项 (A)、(B)、(D) 均存在反例而不恒为奇函数。 -/
abbrev p2_5_stmt : Prop :=
  (∀ (f : ℝ → ℝ) (a : ℝ), Continuous f → a ≠ 0 → Function.Odd (choiceC f a)) ∧
    ¬ (∀ (f : ℝ → ℝ) (a : ℝ), Continuous f → a ≠ 0 → Function.Odd (choiceA f a)) ∧
    ¬ (∀ (f : ℝ → ℝ) (a : ℝ), Continuous f → a ≠ 0 → Function.Odd (choiceB f a)) ∧
    ¬ (∀ (f : ℝ → ℝ) (a : ℝ), Continuous f → a ≠ 0 → Function.Odd (choiceD f a))

end

end awesome_exams.ma117.final.y2019_fall.p2_5
