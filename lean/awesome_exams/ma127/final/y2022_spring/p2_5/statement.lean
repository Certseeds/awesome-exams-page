module

public import awesome_exams.ma127.final.y2022_spring.p2_5.defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p2_5

@[expose] public section

/-!
# MA127 2022 春 期末 填空题 2-5

题面：求
$\displaystyle\int_C yze^{xz}\,dx+e^{xz}\,dy+xye^{xz}\,dz$，
其中 $C$ 是从 $(2,1,0)$ 到 $(0,4,5)$ 的路径。

该向量场是势函数 $\varphi(x,y,z)=ye^{xz}$ 的梯度：
$\nabla\varphi=(yze^{xz},e^{xz},xye^{xz})$，
故积分与路径无关，值为
$$\varphi(0,4,5)-\varphi(2,1,0)=4e^0-1e^0=3.$$
-/

/-- 2-5 题：从 $(2,1,0)$ 到 $(0,4,5)$ 的任意 $C^1$ 路径上该曲线积分等于 $3$。 -/
abbrev p2_5_stmt : Prop :=
  ∀ (γ : ℝ → P3) (a b : ℝ),
    a < b →
      ContDiff ℝ 1 γ →
        γ a = start25 →
          γ b = end25 →
            lineIntegral25 γ a b = 3

end

end awesome_exams.ma127.final.y2022_spring.p2_5
