# σ ≥ 16：三个数值假设已全部在 Lean 4 里证明

> **公开仓库说明：** 本报告写于私人工作目录。文中提到的 `work/`（实验和生成脚本，如 `work/Plan.lean`、`work/CertRun.lean`、`work/cpp`、`work/Milestone2.lean`）没有放进公开仓库，证明也不需要它们。Lake 配置现在是 `lean/lakefile.toml`，`Universal/` 来自 Erik Malkemus 的 [erikmalk/unit-disk-cover](https://github.com/erikmalk/unit-disk-cover)（`fourteen/`，MIT 许可），作为 Lake 依赖引入。也可以直接 `lake build UncondSixteen`，构建时会打印下面的公理。

**结论：** `UncondSixteen.lean` 里的 `theorem sixteen_coverable_unconditional : DiskCover.Universal 16` 没有任何假设，也没有 `sorry`。证明过程不用任何 C++ 程序。

它比三条标准公理多依赖一条：`native_decide` 对一个布尔函数求值的结果。这个布尔函数的正确性已经在 Lean 里对着 `Sixteen.D` 和 `Sixteen.R` 证完，那一部分只用三条标准公理。

## 三个假设的状态

| 假设 | 状态 | 证明 | 怎么算的 |
|---|---|---|---|
| `H_omega` | 已去掉 | `Sixteen.omega_pos`，`Uncond/Omega.lean` | Lean 内核，`decide +kernel`，整数表 |
| `H_ell` | 已去掉 | `Sixteen.ell_pos`，`Uncond/Ell.lean` | Lean 内核，没有 `native_decide` |
| `H_cert` | 已去掉 | `Cert.certOK_sound` 加 `Cert.cert_ok` | 检查程序的正确性由内核验证；程序返回 `true` 这一步用 `native_decide` |

`H_cert` 证的就是原来的不等式，常数还是 `-3/64`，区间还是 `[0,60]`，没有放宽。

## 公理（`#print axioms` 的原样输出）

```
'Sixteen.omega_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sixteen.ell_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cert.certOK_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'sixteen_coverable_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Cert.cert_ok._native.native_decide.ax_1_1]
```

最后一条公理的完整内容（`#check` 的输出）是 `decide (Cert.certOK Cert.coefHex Cert.nodesN = true) = true`，也就是“检查程序求值得到 `true`”。整个项目只有 `Uncond/Certificate.lean` 这一处用了 `native_decide`。

**没有做到的：** 你说的理想情况是 `H_cert` 也用纯内核 `decide`。这一步没有做到：检查用编译后的代码也要 393 分钟 CPU 时间，我没有尝试放进内核跑。所以最终定理除了 Lean 内核，还要信任 Lean 的编译器和运行时（包括大整数库）。

## 怎么验证

```sh
cd lean            # 仓库里的 Lake 工作区（lakefile.toml 在 lean/）
lake build UncondCore Uncond Sixteen
lake env lean --stdin < uncond16/UncondSixteen.lean
```

第一条命令真正做检查，第二条只是读取编译好的结果并打印公理。**先跑第一条再跑第二条**，否则第二条会找不到编译结果，或者读到旧的。

## 编译时间（实测，256 线程的机器）

| 步骤 | 时间 |
|---|---|
| `lake env lean --stdin < UncondSixteen.lean` | 1.5 秒 |
| `Uncond/Certificate.lean`（求值 `certOK`，3,200 个区间） | 3 分 20 秒（393 分钟 CPU 时间） |
| `Uncond/Ell.lean` | 23.1 秒 |
| `Uncond/Spec.lean` | 21.4 秒 |
| `Uncond/Data.lean` | 14.4 秒 |
| `Uncond/` 里其余每个文件 | 5 秒以内 |

`certOK` 总共要约 6.5 小时 CPU 时间，靠并行压到 3 分多钟。核少的机器会慢很多，我没有在别的机器上跑过。

## 检查程序做了什么

所有数都是整数，单位是 2^-48，每个数带一个误差上界。

- **D 的上界**（`UncondCore/Cover.lean`）：把 16×16 个格子自适应地切小，在每个小块上给出被漏掉的弧长的上界，再乘宽度求和。结果是区间两端的两个数，D 在区间内不超过它们的线性插值。
- **R 的上界**（`UncondCore/Radial.lean`）：先算出 5,058 个非零系数，再计算 J₀ 的和。区间内部用两端的值加二阶导数的上界控制。
- **半径 0 到 1/1024**：用另外证明的 `D ≤ 4`，不走几何计算。
- **区间表**（`UncondCore/Plan.lean`）：3,200 个连续区间，是 `work/Plan.lean` 搜出来的。它只是提示，每个区间都由 `certOK` 重新检查，写错只会让检查失败。
- **浮点数**：只用来猜切点和角度。正确性证明对任意浮点值都成立。

正确性证明在这些文件里：

| 文件 | 内容 |
|---|---|
| `Uncond/Num.lean` | 加减乘除、开方、cos、sin、π 的误差界 |
| `Uncond/Bessel.lean` | J₀、J₁ 的级数（x ≤ 25/2）和渐近式（x ≥ 12） |
| `Uncond/Moment.lean` | 高斯求积的误差界 |
| `Uncond/Data.lean` | 检查程序里的数据表等于 `Sixteen.lean` 里的 |
| `Uncond/Arcs.lean`、`Boxes.lean`、`Cover*.lean` | D 的上界正确 |
| `Uncond/Spec.lean`、`Osc.lean` | R 的上界正确 |
| `Uncond/Final.lean` | 合起来得到 `certOK_sound` |

## 证明过程中发现并改掉的错误

检查程序的 `refine` 原来在区间两端分别取较小值，这在数学上不成立（例如 (0,1) 和 (1,0) 都是正确的界，分别取小得到的 (0,0) 就不是）。这是在写正确性证明时发现的。改掉之后，整张区间表重新算过，这份报告里 `certOK` 的结果都来自改正后的程序。

## 旁证

- 我把原来的 C++ 程序复制到 `work/cpp` 跑过一次，两个检查都通过。它的常数项 −1.622322 和尾项 0.050887 与 Lean 算出的一致。最终定理不依赖它。
- 编译成独立程序的同一套检查（`work/CertRun.lean`）也跑过一次：3,200 个区间，0 个失败，198 秒。

## 改动过的文件

- 新增：`UncondSixteen.lean`、`UncondCore.lean`、`UncondCore/`、`Uncond/`、`REPORT.md`、`work/`（实验和生成脚本，证明不需要）。
- 修改：`lakefile.toml`，加了新的编译目标。原文件备份在 `work/lakefile.toml.orig`。
- 没动：`Sixteen.lean`、`Universal/`、`verifier/`。
- 这个目录不是 git 仓库，所以没有提交记录。只去掉 `H_omega` 和 `H_ell` 的第二阶段版本保存在 `work/Milestone2.lean`。
- `work/` 里有几个草稿文件含有 `sorry`（例如 `work/final/Stub.lean`）。它们没有被任何证明文件引用；`UncondCore/`、`Uncond/`、`UncondSixteen.lean`、`Sixteen.lean` 里搜 `sorry` 是零命中。
