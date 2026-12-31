# Study 871 · Verification

[论文入口 · Overview](../../papers/871.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

本稿的主要普遍性定理从有限简单图的公理出发在 Lean 中证明。对齐两图时，先用指定同构识别保留点，再任选对应标记缺失点。程序单独核验十二组局部数据。两侧能否扩张成完整摩尔图仍然未知。没有给出无条件的彼得森副本正下界。

## Formal statements

[P871.lean](P871.lean) imports Std. [build.log](build.log) contains 78 axiom reports. The namespace is S871.Moore. The finite type is supplied with a complete duplicate-free enumeration. The graph structure specifies symmetry, irreflexivity, degree 57, no triangles, at most one common neighbour for distinct points, and existence of a common neighbour for each nonedge between distinct points. Order3250 supplies the order for numerical moment bounds.

- Agree means equality of the induced graphs on the complement of T. Fit compares two candidate vertices on the known part. Neither assumes that the graphs are isomorphic. The paper identifies the retained labels by a prescribed partial isomorphism and aligns the other labels arbitrarily.
- budget, cheapCore, missing, twice, rich, longLine, boundary and makeRigid reduce a failed step to two retained points of missing degree 55. Rigid.apart and Rigid.impossible exclude the two possible intersections. extendOne, extend and uniqueIso prove reconstruction. The theorem sharp builds a relabelled graph at an arbitrary edge of any host. This proves sharpness for extension of a given correspondence, conditional on a host existing.
- Stable means every vertex outside S has an identical open neighbourhood in both graphs. change and coverChange constrain the endpoints of every edge lost or gained. exchange, firstMoment, secondMoment and mass give the support bound. The theorem distance produces an isomorphism fixing the complement of S and moving at most 111 vertices if S has size at most 740.
- pet gives an explicit graph on Fin 10. occurs requires an injective induced embedding in the designated region. localSeparation, exterior, linearExterior and branchSpread give the lower bounds of 741 vertices, 708 minus 32 times the branch count in the exterior, and 30 affected branches overall. In the rooted application the parent labels and child sets are aligned and S is the set of vertices with different neighbourhoods. The graph-to-branch description and alignment conventions are explained in Sections 14–16.
- No assertion of host existence or joint extendibility enters the Lean proof as a new axiom. Theorems about comparisons of two hosts take the two graph structures as arguments. The local example files are checked separately, without an assumption of full extendibility.

## Independent computations

[check.py](check.py) audits the declarations, enumerates numerical possibilities for the obstruction and checks the bounds on sums of squares using balanced integer lists. The reported first admissible sizes concern these numerical tests only. See [check.log](check.log).

[examples.py](examples.py) reconstructs both versions of every local graph and checks the counts in [examples.log](examples.log) by an all-root enumeration. The final two columns are conditional lower bounds for any two aligned extensions. The script does not construct either extension.

[old.txt](old.txt) and [joins.txt](joins.txt) reproduce the [old matchings](../870/old.txt) and [attachments](../870/joins.txt) from Study 870 at commit 195a91012ba36387dcfa81152cc642c1b84a6afe. Both hashes are pinned. The first line of each old block lists m, the old branch count b, and a colour word. Old permutations follow in lexicographic order on pairs i less than j. The joins header lists m,b,h and four witness labels. Then come b maps from U to old branches, b from V, and one from U to V. Images use the zero-based alphabet `0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrst`.

[edits.txt](edits.txt) contains the edit lines of [Study 870](../870/trials.txt). Each gives m, then the side (0 for U, 1 for V), followed by the row cycle. In the map to h each listed row receives the previous image of the next row, cyclically. The rest of the Study 870 data concern a different experiment and are unnecessary here.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay871
cd replay871
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 40 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
