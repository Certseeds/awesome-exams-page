module

public import awesome_exams.ma127.final.y2023_fall.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p5

@[expose] public section

/-!
# MA127 2023 秋 期末 第五题

题面：用 Lagrange 乘子法求函数
$f(x,y,z)=x^{5/2}+y^{5/2}+z^{5/2}$
在球面 $x^2+y^2+z^2=1$ 上的最小值与最大值。

独立核算：先说明定义域：由于 $x^{5/2}$ 要求 $x\ge0$，
自然实定义域为球面与第一卦限 $x,y,z\ge0$ 的交（见 `defs.lean`）。
令 $s_1=x^2,\ s_2=y^2,\ s_3=z^2$，则 $s_i\ge0$，$s_1+s_2+s_3=1$，
且
$$f=x^{5/2}+y^{5/2}+z^{5/2}
  =s_1^{5/4}+s_2^{5/4}+s_3^{5/4}.$$
函数 $t\mapsto t^{5/4}$ 在 $[0,\infty)$ 上严格凸，由 Jensen 不等式
$$\frac{s_1^{5/4}+s_2^{5/4}+s_3^{5/4}}{3}
  \ge\left(\frac{s_1+s_2+s_3}{3}\right)^{5/4}
  =\left(\frac13\right)^{5/4},$$
等号当且仅当 $s_1=s_2=s_3=1/3$。故最小值
$$3\cdot3^{-5/4}=3^{-1/4}=\frac{1}{\sqrt{\sqrt3}},$$
在 $(1/\sqrt3,1/\sqrt3,1/\sqrt3)$ 唯一取得。
另一方面，对 $0\le t\le1$ 有 $t^{5/4}\le t$，
故 $f\le s_1+s_2+s_3=1$，等号当且仅当每个 $s_i\in\{0,1\}$，
即恰有一个坐标为 $1$、其余为 $0$。
故最大值为 $1$，在 $(1,0,0),(0,1,0),(0,0,1)$ 取得。
（用 Lagrange 乘子法：$\nabla f=\frac52(x^{3/2},y^{3/2},z^{3/2})$，
约束梯度为 $2(x,y,z)$，比较各分量也可得到坐标相等的情形，
候选值有 $1$、$2^{-1/4}$ 与 $3^{-1/4}$，其中 $2^{-1/4}$ 对应恰有两个正坐标，
不是全局最值。）
-/

/-- 第五题：在球面第一卦限部分上，$f$ 的值域为
$[1/\sqrt{\sqrt3},1]$，最小值唯一在 $(1/\sqrt3,1/\sqrt3,1/\sqrt3)$ 取得，
最大值在三个坐标轴端点 $(1,0,0),(0,1,0),(0,0,1)$ 取得。 -/
abbrev p5_stmt : Prop :=
  minPoint5 ∈ domain5 ∧
    maxPoint5a ∈ domain5 ∧
      maxPoint5b ∈ domain5 ∧
        maxPoint5c ∈ domain5 ∧
          f5 minPoint5 = minValue5 ∧
            f5 maxPoint5a = maxValue5 ∧
              f5 maxPoint5b = maxValue5 ∧
                f5 maxPoint5c = maxValue5 ∧
                  (∀ p : P3, p ∈ domain5 →
                    minValue5 ≤ f5 p ∧ f5 p ≤ maxValue5) ∧
                    (∀ p : P3, p ∈ domain5 →
                      f5 p = minValue5 → p = minPoint5) ∧
                      (∀ p : P3, p ∈ domain5 →
                        f5 p = maxValue5 →
                          p = maxPoint5a ∨ p = maxPoint5b ∨ p = maxPoint5c)

end

end awesome_exams.ma127.final.y2023_fall.p5
