# 31　三条随机捷径的最后共端点最优概率与全局相变

**The last optimal hub probability and a global transition for three stochastic shortcuts**

Zijia Zhang · 2026-12-17 · Stochastic Shortcuts on a Path, XXXI

[中文 PDF](papers/Transition_ZH.pdf) · [English PDF](papers/Transition_EN.pdf) · [数值复算 · Solver](checks/solve.py) · [示例输出 · Output](checks/solve.txt)

> **复现状态**　两份论文及数值复算脚本已经公开。完整 Lean 包在本地验证通过，但上传中断。本目录现有 283 个前作依赖模块，缺少第 31 篇的 67 个新模块和完整日志。PDF 第 9 节的构建与证书审计命令需要完整包，当前快照尚不能独立执行它们。
>
> **Reproduction status**　This snapshot includes both manuscripts, the numerical reconstruction and 283 inherited modules. The upload of the full locally verified archive was interrupted. The 67 new modules and complete build log are missing. The Lean build and certificate audit in Section 9 require the complete package.

## 主要结果 · Results

在单位线段上预置三条独立开通、通行代价为零的双向捷径，目标是最小化两个独立均匀点之间的期望最短距离。以 $r$ 表示在 $0<p<1$ 内仍有全局最优共端点布局的最大概率。严格区间为

$$
0.163550351076339787979308972493 < r < 0.163550351076339787979308972494.
$$

For $0.163550351\le p<1$, a hub is globally optimal precisely when $p\le r$. In $[0.163550351,0.1635503511]$, the winning layouts up to reflection and relabelling are $H=(ab,ac,ad)$ below $r$, $W=(ac,ad,bd)$ above $r$, and both at $r$. Here $a<b<c<d$. Counting labels and reflections gives 12, 24 and 12 layouts. The derivative of the optimal value falls by between 0.000647096180249 and 0.000647096180250.

本文未证明更早的整个区间都由共端点布局获胜。非对称布局的完整分类也仅针对上述小区间。

## 数值复算 · Numerical reconstruction

Run the following command in this directory with Python 3.10 or later. Only the standard library is used.

```sh
python3 -B checks/solve.py
```

The solver applies Newton iteration to eight stationarity equations and one equal-value equation. Additional decimal places are numerical approximations. The enclosure and global classification require the proofs.

## 本地核验记录 · Local verification record

The clean run reported the following summary before the interruption.

```text
350/350  TransitionMain
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
Target TransitionMain
350 modules, 619 axiom reports
```

The allowed dependencies for the printed axiom checks were `propext`, `Classical.choice`, and `Quot.sound`. The report count includes repeats. The separate exact arithmetic audit expanded 12 identities with 220 coefficients each. It checked 12 rational geometries by direct integration.

The following statement records the main theorem as checked locally. Its imports are among the missing modules.

```lean
import Count31
import Corner31

namespace LimitPath
theorem transition31 :
 left31<critical31 ∧ critical31<right31 ∧
 IsGreatest {p : ℝ | 0<p ∧ p<1 ∧ HubAt p} critical31 ∧
 (∀ p, lo31≤p → p<1 → (HubAt p ↔ p≤critical31)) ∧
 (∀ p, Band31 p → (Tie31 p ↔ p=critical31)) ∧
 (∀ p, Band31 p → p≠critical31 → Nat.card (All31 p)=12) ∧
 Nat.card (All31 critical31)=24 ∧
 ¬ DifferentiableAt ℝ bestValue24 critical31 :=
 ⟨marked31.1,marked31.2.1,greatest31,fun _=>finalInterval31,fun _=>one31,
   fun _=>twelve31,twentyFour31,corner31⟩
end LimitPath
```

The SHA-256 digest of the locally tested ZIP was `f2163a8a65ef88994e02263d6ca24e4e033b7a9cb4737bf935b0e4c0aff063b9`. It identifies the original archive for recovery. The ZIP is absent from this snapshot.

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化、计算与双语写作。未经同行评审，不主张优先权。AI-assisted working manuscript without peer review or a priority claim.
