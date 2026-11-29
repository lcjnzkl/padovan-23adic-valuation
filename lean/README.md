# Padovan 的 Lean 证明

**可以不借用文献定理验证两件事：23 进分支保持所有距离；所有非负下标的阶乘乘积解表。** 对包括负下标在内的全表，唯一的数学输入是 Bravo (2023) 式 (3.6) 的下界。它是定理的参数，不是写进环境的公理。

## 入口

| 在 Lean 中查看 | 实际断言 |
|---|---|
| `Padovan.Prime23.branch_congr` | 对所有整数 `j,t,u` 以及所有自然数 `k`，`23^k` 整除 `P(j+22t)-P(j+22u)` 当且仅当它整除 `t-u`。这是含零差在内的精确估值律。 |
| `Padovan.Prime23.tower_bijective`、`same_digits`、`extends_integers` | 在相容剩余类系 `(x mod 23^k)` 上，分支延拓为双射，且任意两点的前 `k` 位相同当且仅当其像的前 `k` 位相同。`root_digits` 给出到该支唯一零点的距离判据。 |
| `Padovan.positive_table` | 对每个 `x : Nat`（含零）及任意 `ms : List Nat`，精确判定 `P(x) = ∏ m!`，**无文献假设、无需预设因子个数和大小**。 |
| `Padovan.full_table` | 同一份“下标、值、全部因子表示”解表，对 `n : Int` 成立，显式要求 `input : Padovan.Bravo36`。 |
| `Padovan.two_nonunit_factorials` | 若两个参数都至少为 2，全部解为 `n=-18,-15,6` 时的 `2!·2!` 与 `n=10` 时的 `2!·3!`（可交换），负下标同样使用 `Bravo36`。 |

`rows` 给出全部 18 对下标与值；`shapes` 列出值和相应 `2!`、`3!` 的出现次数。`full_table` 同时要求列表中没有大于 3 的参数；不限制顺序，也不限制 `0!` 与 `1!` 的个数。因此它判定的是**每一种表示**，不只是得到五个数值。

## 唯一的外部数学输入

`Bravo36` 的内容是：存在实数 `r>1`，`r^3=r+1`，并且对每个自然数 `x≥18`，

\[
r^{x/2-9400000000000000\log x}< |P_{-x}|.
\]

这里是实指数和自然对数，初值为 `1,1,1`。出处：[E. F. Bravo, *Common Values of Padovan and Perrin Sequences*, §3, (3.6)](https://doi.org/10.1007/s00009-023-02467-2)。Lean **没有**从头证明 Matveev 的对数线性型定理或这条已发表的推论；项目里也**没有**声明 `axiom bravo : Bravo36`。查看 `full_table` 的类型就能看见这个边界。只看 `#print axioms` 无法发现定理的参数，不能据此把全整数结论说成无条件的 Lean 定理。

## 为什么这不只是重跑一次枚举

- `Basic.lean` 和 `Transition.lean` 从三个初值构造有符号下标的状态，证明前后转移互逆、整数轴上的递推和矩阵幂公式。`Prime23.lean` 与 `Tower.lean` 由此证明各个精度的差分与双射；不使用 Python 的周期扫描或分支表。
- `LocalHeight.lean` 证明：若 `P(n)≠0` 且 `2^k ∣ P(n)`，则 `2^k ≤ |n|+28`。`Growth.lean` 把它变为阶乘乘积的大小界；正向增长已足以排尽所有大正下标。
- `Enclosure.lean` 证明有理区间四则运算的包围性质；`Phase.lean` 据此验证 384 位网格上的复相位证书。它证明的是复数本身满足 `‖z^Q-1‖<2^-65` 和 `Re(η^Q)<0`（`Q=24485761152891154231`），而不仅是两个整数比较返回真。`Binet.lean` 把这两个单位复数从实际递推的特征根构造出来。
- `Classification.lean` 把 `Bravo36` 用在超大负下标，再用相位分离排除剩下的 `|n|>10000`。`Factorials.lean` 和 `Window.lean` 从任意因子列表证明有限筛选不会漏解，在 `[-10000,10000]` 上用内核检查确切递推。Lean 走的是**独立于 Python 的 23 进筛**的路线：不读取 CSV、脚本输出或预先选出的 21 对候选。

这里对方向 A 形式化的是 **Padovan 在 23 处的定理**，不是任意三阶递推的分类。`Tower` 直接定义为剩余环的逆极限；没有把它与 Mathlib 的另一种完备化实现 `PadicInt` 再作一次类型同构。论文中的 Knight–Webb 对照、一般小素数判据、模 59 的整数零点证书、最小周期及 CSV 的具体数字，也不列为本 Lean 工程已证明的定理。

## 复核

版本锁在 `lean-toolchain` 和 `lake-manifest.json`：Lean/Mathlib `v4.36.0`。已安装 Elan 后，在本 `lean` 目录运行：

```sh
lake exe cache get        # 新环境可先下载 Mathlib 编译缓存
lake build                # 默认目标包括 Audit
lake env lean Audit.lean  # 重新显示逐项公理依赖、主要定理类型和 Bravo36 的定义
```

本机若 PowerShell 找不到 `lake`，先执行 `$env:Path = "$env:USERPROFILE\.elan\bin;$env:Path"`。不需要 Python 或外部求解器。本机首次构建用 `.lake/packages` 的目录联接复用了已有依赖缓存，9 个依赖的 Git 提交均已与锁文件核对；不要在这个共享缓存里改依赖。移交时只带源文件和锁文件，不带 `.lake/`，新环境按上述命令获取独立依赖即可。

`Audit.lean` 用 `Lean.collectAxioms` 检查 13 个入口的传递依赖，出现 `propext`、`Classical.choice`、`Quot.sound` 之外的公理就使构建失败。因此 `sorryAx`、自定义“研究公理”或依赖原生编译器判真的捷径不能混入这些定理。数值证书使用普通内核归约。
