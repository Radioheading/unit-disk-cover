# sigma ≥ 17 的 Lean 证明：进度报告

最后更新：2026-12-25。Lean 4.37.1，Mathlib v4.37.1。

> **公开仓库说明：** 本报告写于私人工作目录。文中提到的 `work/`（包括 `work/cpp17/`）、`markplan` 程序、`UncondPhi/` 和 `PhiCore/` 没有放进公开仓库；最终定理只依赖 `lean/uncond16/` 里已发布的文件。Lake 配置现在是 `lean/lakefile.toml`，在 `lean/` 里运行 `lake build UncondSeventeenM4`。

## 结论

第一个目标已完成：`H_marked_radial` 已在 Lean 里证明，现在只剩一条前提 `H_phi_neg`。

```lean
theorem seventeen_coverable_one_premise
    (H_phi_neg : ∀ a b c, Domain a b c → Phi a b c < 0) : DiskCover.Universal 17
```

- 文件：`UncondSeventeenM4.lean`。复现命令：`lake build UncondSeventeenM4`
- 0 个 `sorry`，没有手写的 `axiom`。

第二个目标（`H_phi_neg`）还没完成，见最后一节。

## 用到的公理（`#print axioms` 的实际输出）

| 定理 | 公理 |
|---|---|
| `Cert.Mark.certOK_sound`（新检查器的正确性） | `propext`、`Classical.choice`、`Quot.sound` |
| `Cert.certOK_sound`（16 点检查器的正确性，原有） | 同上三条 |
| `seventeen_coverable_one_premise` | 同上三条，加两条 `native_decide` 公理 |

两条 `native_decide` 公理是：

1. `Cert.cert_ok`：16 点定理原有的那一次，在 `Uncond/Certificate.lean`。普通点对的不等式直接用它，没有重新计算。
2. `Cert.Mark.cert_ok`：这次新增的一次，在 `Uncond/MarkCertificate.lean`。

所以最终定理依赖 Lean 编译器对这两个布尔函数的求值，不是纯内核证明。

## 证明思路

`RadialBounds` 要求存在常数 t，使所有有序点对的比较函数小于 t（两个普通点）或 -7t（其中一个是标记点，半径 799/800）。

- **两个普通点**：比较函数等于 16 点定理里的 `D + R` 加一个常数。取 t = -3/64 + 这个常数，直接用已有结论。
- **标记点和普通点**：需要证明 (两个方向修复代价的平均) + (混合点对的径向函数) < 21/64，范围是 [0, 60]。这一条用新检查器。

新检查器把 [1/1024, 60] 分成 2821 段，[0, 1/1024] 单独处理。区间表 `UncondCore/MarkPlan.lean` 只是提示，写错了检查会失败，不会让错误结论通过。

## 实测时间（256 线程）

| 步骤 | 时间 |
|---|---|
| 生成区间表（`markplan`，只需跑一次） | 1 分 48 秒 |
| 编译并运行新证书（`Uncond.MarkCertificate`） | 127 秒 |
| `UncondSeventeenM4.lean` 自身 | 8 秒 |

## 新增文件

| 文件 | 内容 |
|---|---|
| `UncondCore/Mark.lean`、`MarkSpec.lean`、`MarkFinal.lean` | 检查器程序（不依赖 Mathlib，可编译成机器码） |
| `UncondCore/MarkPlan.lean` | 2821 段区间表 |
| `Uncond/MarkArcs.lean`、`MarkBoxes.lean`、`MarkCover.lean`、`MarkSum.lean` | 修复代价上界的正确性 |
| `Uncond/MarkSpec.lean` | 频谱系数的正确性 |
| `Uncond/MarkFinal.lean` | 整个检查器的正确性 |
| `Uncond/MarkCertificate.lean` | 唯一新增的 `native_decide` |
| `UncondSeventeenM4.lean` | 与 `Seventeen.Marked` 的连接和最终定理 |

原有的 Lean 文件没有改动。`lakefile.toml` 只在末尾追加了 `SeventeenM3`、`markplan`、`UncondSeventeenM4` 三项。

## 第二个目标：`H_phi_neg`

**目前还没有证完，`seventeen_coverable_unconditional` 还不存在。** 下面是实测过的可行性和已经写好的部分，本节会随进度更新。

### 可行性（C++ 实测，机器 256 线程，`work/cpp17/`）

原程序的角度误差估计用了一个很难在 Lean 里证明的论证。我换成了能直接证明的写法，再跑完整扫描，看它还够不够用。

| 目录 | 改动 | 线程 | 结果 |
|---|---|---|---|
| `runA` | 原程序，不改 | 60 | 剩 0 个盒子，302 s |
| `runB` | 去掉 J 这一项 | 60 | 盒子数一直涨，手动停掉。所以 J 不能省 |
| `runC` | 所有上界加 0.002 | 60 | 剩 1778 个，都在 (16.4, 16.4, 28.37) 附近。所以那里的余量不到 0.002 |
| `runJ` | 换成可证明的角度误差、简单的夹角公式、边长为 2 的幂的网格 | 80 | **剩 0 个盒子，246 s** |
| `runL` | 在 `runJ` 上再把锚点的查表换成更简单的面积公式 | 100 | 剩 117 个，404 s。再加一轮细分才够 |

结论：换成可证明的写法以后，数值上仍然成立。

### 耗时估计（不是实测）

Lean 的角度累加循环，一对弧实测约 530–560 ns，C++ 是 34 ns，慢约 16 倍。按这个比例，完整扫描在 200 个线程上大约要半小时。这个数是推算的，没有整个跑过。

### 已经写好、能编译、没有 `sorry` 的部分

- `UncondPhi/Corr.lean`：两组弧错开一个角度后的重叠长度公式，以及用直线夹住它的上下界。
- `PhiCore/Sweep.lean`：角度累加的计算代码（正确性还没证）。
