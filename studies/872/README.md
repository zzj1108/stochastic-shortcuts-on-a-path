# Study 872 · Hexagon flips and the Petersen component gap

[论文入口 · Overview](../../papers/872.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

研究稿，未经同行评审。给定 57 度直径二摩尔图，六圈翻转图中的彼得森分量有 10 个状态，其余分量至少有 270 个状态且围长至少为 9。文中未证明必有彼得森分量。完整推导结合纸面证明、Lean 引理与独立复算，核验范围见第 19 节。

## What the checks establish

[P872.lean](P872.lean) uses Std. The geometry consists of undirected loopless adjacency, triangle exclusion, uniqueness of a common neighbour for distinct vertices when it exists, and existence on distinct nonedges. A Petersen witness is an induced embedding of a fixed nine-slot model plus a vertex joined precisely to the three tips.

* The file proves the flip and fourth-branch lemmas, including induced edges after replacement. From periodic charts of nonbacktracking walks, it proves a Petersen witness at periods one through eight. For open periods nine and ten it verifies the lags, distinct moving labels and slot constraints, including the common centre at nine.
* For actual matching incidences, the inverse steps and the four-iterate identity are derived in recoverAB, recoverAC, recoverBC and geometricOrderFour. The latter assumes the three families of replacement paths. Given the specified embedded 21-point graph, outsideTwo proves the two-contact cap.
* Weight, packing and component inequalities are checked with explicit numerical hypotheses. The underlying arguments producing the hypotheses, including passage to charts, the orbit and window counts, the global support construction, the order-26 spectral exclusion and assembly, are mathematical proofs in the paper. The 270 theorem is not an end-to-end formalization. No unconditional positive lower bound for P is asserted.

[check.py](check.py) matches every theorem to its [axiom report](build.log), checks the Lean shell tables against a separate construction, enumerates degree-four and degree-five face families, and rechecks the arithmetic in [check.log](check.log).

[examples.py](examples.py) implements two independent ways to count open nine- and ten-cycles. Direct searches of the flip graph are compared to first returns at claws and pentagons of the original graph. The results in [examples.log](examples.log) include the degree-seven graph, three small tests, and two local graphs with their edited versions from Study 871 (records 3 and 14). Only complete hosts must have all flips available. The local data test the cycle correspondence and do not establish realizability or the component bound in a full degree-57 graph.

The matching inputs [old.txt](old.txt), [joins.txt](joins.txt), [edits.txt](edits.txt) and parsing convention come from [Study 871](../871/README.md) at 03ae46713716cd2dc1cfb77167fb63e5b49e447e. The parser checks all input records and the geometric audit uses the two specified pairs. The degree-seven construction follows [Study 870](../870/small.py).

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay872
cd replay872
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 40 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
