# 582　Cycles and stability at critical support

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Measuring deviations

Take an integer vector d with Ad≡2d modulo five on a degree-57 diameter-two Moore graph. Let U indicate nonzero residues. Encode the signs of ±1 and ±2 separately by R and T, zero elsewhere. Set p=AU, a=AR, b=AT and s=ΣU.

> **At s=90 each opposite pair is balanced. Every supported vertex has exactly two supported neighbours, both of its own residue. Off the support only 0, 2, 3 and 5 occur as possible values of p.**

Study 581 gives a nonnegative local quantity L and its total W.

    L = 5(p²+Up) − 10p − 3(a²+b²+Ra+Tb) + 8U

    W = 5s(s−90) − 3((ΣR)²+(ΣT)²)

On the support a completion of squares gives three nonnegative terms.

    L = 2(p−2)² + 3(p²−a²−b²) + 3(p−Ra−Tb)

The last two signs follow from |a|+|b|≤p. For t positive, at most W/(2t²) supported vertices have internal degree differing from two by at least t.

## What equality permits

### No sign changes on internal edges

At s=90 nonnegativity forces W, both sign sums and every L to vanish. On the support p=2 and Ra+Tb=2. Each neighbour contributes at most one to the latter expression, attaining one precisely for an identical residue. Every connected component is therefore a monochromatic cycle.

By A²+A=56I+J an adjacent pair has no common neighbour and any distinct nonadjacent pair has just one. Triangles and quadrangles are excluded. Each occupied residue contains at least five vertices.

### Four exterior possibilities

Off support 3(a²+b²)=5p(p−2) at equality, excluding p=1 and 4. Also L≥2p(p−5), so p≥6 costs at least twelve. Even away from equality there are at most W/12 such exterior vertices.

### Verification

P582.lean checks balance, the pointwise stability estimate and both degree restrictions. The cycle interpretation and counts of exceptions are deductions in the text.
