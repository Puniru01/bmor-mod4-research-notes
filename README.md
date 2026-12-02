# 模 4 素数幂计数的起点估计与有限区间核验

这是 Puniru01 对哥德巴赫项目任务 `L-goldbach-cut-210bb614adf36e462009f5f5` 的独立探索记录。2026 年 12 月 2 日，平台已通过其他提交并结案。本仓库公开此前得到的局部结果，方便复算或复用。本轮没有向任务台提交证明。[原任务](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-cut-210bb614adf36e462009f5f5)

## 80 亿处的条件定理

记 $N=8\times10^9$，$\psi_a(N)$ 为所有满足 $k\leq N$ 且 $k\equiv a\pmod4$ 的整数的 von Mangoldt 权重之和。对 $a=1,3$，在 $x_j=\lfloor N/2^j\rfloor$（$0\leq j\leq31$）记录不超过 $x_j$ 的该类素数的个数及一次、二次、三次幂和。

Lean 定理 `seed_coprime_of_rows` 证明，如果上述两个余数类在这 32 个端点上的矩等于给定表值，那么对每个与 4 互素的 $a$ 都有 $|\psi_a(N)-4\times10^9|\leq200000$。这 32 个端点的表值真实性仍有待全部通过 Lean 核验，因此目前取得的是附有明确表值前提的起点估计。证明在每个二分区间对素数对数作三次多项式估计，用二阶矩修正上界，再用 Mathlib 的 Chebyshev 估计控制高次素数幂。在相同前提下，余 3 一侧的素数对数和上偏差至多 64,553，高次素数幂至多增加 135,265，合计 199,818。[条件定理](DyadicSeedRows.lean) · [数值界](DyadicSeedNumbers.lean) · [高次素数幂估计](SeedPrimePowers.lean)

| 核验对象 | 已取得的结果 |
|---|---|
| 原始 74 行矩表 | Python 用整数整商筛重算两类各四项，共 592 个值。 |
| 表值与真实素数矩的 Lean 等式 | 在 2、31、125、500 四个端点直接核验了全部八项。其余端点的真实性仍属于局部归约的待证部分。[直接核验](MomentDirect.lean) |
| 整商筛的一步更新 | 对任意自然数阶证明了按奇素因子删除合数时的更新公式，并证明终止状态给出真实素数矩。[筛递推](ModFourMomentStrike.lean) |
| 从 80 亿到 8,000 亿 | 对随包计数证书的 86,812 个网格逐格进行外部整数回放。按起点共同误差 200,000 计算，两类最小余量分别约 64,545.56 和 39,378.32。默认回放独立复算抽查格和端点总数，另有全量重筛选项。该区间尚未由本研究完成 Lean 全称证明。[回放报告](finite/BMOR4_Final_Replay.json) |
| 8,000 亿以上 | 候选推导使用项目锁定的 GRH 定理和社区模块。实际导入已确认 GRH 接口类型。研究停止时，整份尾段候选尚未完成真实依赖下的编译，单独存放于 [analytic](analytic/TailKernel.lean)。 |

## 有限段与解析尾段的衔接

本仓库有限段计算的终点为 $8\times10^{11}$，解析候选 `projectReal` 也从这一数值开始。只有完成起点矩表认证、有限段全称证明和解析尾段真实依赖下的验证，才能将它们连接为所需的全范围结论。

BMOR 官方表给出 $q=4$ 的分段点 $x_2=4\times10^{13}$，其数值为本仓库有限段终点的 50 倍。若沿该表对应的原路线复现，需要处理到这一分段点的有限范围。能否用本仓库另一条 GRH 候选在 $8\times10^{11}$ 提前接上，仍取决于候选的完整验证。[BMOR 官方表](https://nt.math.ubc.ca/BeMaObRe/c-psi-theta-pi/c_all_rounded.txt) · [相关讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7396#discussioncomment-20076938)

## 复现

在仓库根目录运行。Lean 工具链为 4.36.0，Mathlib 提交固定在 `lakefile.toml`。默认构建目标包括起点条件定理、四个直接核验端点和筛递推。原研究工作区成功运行的代表性输出保存在 [checks](checks)。

```sh
lake update
lake exe cache get
lake build
python -B finite/check_seed_moments.py
```

有限段回放需要 Python 3.10 或更高版本，以及能从命令行调用的 `cc` 和 `g++`。下面第一条检查随包数据，第二条还会重新筛出每个网格的计数，计算量较大。运行时请保留 Python 的断言。

```sh
python -B finite/BMOR4_Packed_Replay.py
python -B finite/BMOR4_Packed_Replay.py --resieve
```

局部证明、程序和复核使用了 ChatGPT Pro 与 Codex。对数估计复用了原项目已核验任务中的方法，出处保留在 [LogOracle.lean](LogOracle.lean)。这些材料未经过独立同行评审。
