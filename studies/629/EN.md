# A cross-adjacency obstruction to projection equality

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

Study 628 bounded the combined exception count below by 760 using rank. We prove equality would produce two families of independent triples with at most 13680 directed edges between their supports, whereas the spectrum requires at least 27500. The proof gives a general restriction on orthogonal families of triples.

## 1   The two families at equality

Let X have parameters (3250,57,0,1). Let W be its binary nonedge projection. For a triple R write V(R) for the plane of even vectors on those three coordinates. Study 628 gives the decomposition below with N equal to D plus F.

    W = sum_i M_i          M_i = W U_i W

For a separated exception R(i) is the endpoint triple and S(i) the centres. The row space of U is V(R) and its column space is V(S). For an even concurrent transport the triples coincide and U is triangle adjacency. Each triple on either side is independent in X. Distinct centres share an endpoint and hence are nonadjacent.

Assume N is 760. Since W has rank 1520 each M has rank two and the images form a direct sum. W acts identically on its image, so a vector of the jth image has only its jth component in that decomposition. Hence for distinct i and j, M(i) kills the jth image.

## 2   Rectangle parity

Full rank two identifies the row space of term i with W V(R(i)) and the column space of term j with W V(S(j)). By symmetry and idempotence, for x,y in the first triple and a,b in the second,

    W(x,a)+W(x,b)+W(y,a)+W(y,b) = 0       i different from j

Replacing W by closed adjacency I plus A preserves rectangle sums because four ones cancel. Every rectangle in this three-by-three cross table therefore contains an even number of ones.

## 3   Exclusion of an isolated one

Suppose a one is alone in both its row and column. Move it to the top left. The four rectangles containing it force the bottom two-by-two block to be all ones. For disjoint triples this gives a quadrangle.

If the triples intersect, a shared vertex gives an isolated diagonal one by independence. A second shared vertex would give another isolated one, impossible in the full bottom block. Without a second shared vertex the bottom block is a quadrangle on four distinct vertices. Thus different-index cross triples are disjoint and every edge has a companion at some endpoint.

## 4   Counting distinct edges globally

Let R and S be the unions on both sides. Count directed edges from R to S. At most six per term occur within matching indices, since a concurrent term has no such edge and a separated term gives a chordless hexagon. For any remaining edge choose a different-index table containing it. Section 3 puts it in a two-edge fork.

The leaves of a fork belong to a single triple. Each side has at most 3N leaf pairs. Each pair has a unique common neighbour in the whole graph, hence covers at most two edges of the given orientation. Repetition of a vertex in other triples cannot increase the edges covered by the same pair.

    edges(R,S) <= 6N + 2(3N+3N) = 18N

This holds for any two families satisfying the cross condition of Section 2 with at most six same-index edges per term, independently of the exceptional decomposition.

## 5   Edges forced by the spectrum

Total row rank is 1520 and before compression the row generators lie in the even space on R, forcing at least 1521 points in R. The column argument gives the same for S. Let s,t be their sizes. Subtract the means from both indicators. Each centred norm is at most half the square root of 3250.

On the orthogonal complement of constants the real adjacency matrix has operator norm eight. Expand its bilinear form on the two indicators. The mixed terms vanish and Cauchy gives

    edges(R,S) >= 57st/3250 - 8*3250/4 > 27574

Equality would allow at most 13680 edges, a contradiction. Thus D plus F is at least 761. This lower bound does not rule out zero Petersen count.

## 6   Scope of checks

The program scans 512 binary tables and lists the 32 passing rectangle parity with fork counts. Some passing patterns contain quadrangles, so individual edge coverage is proved separately. Appendix B uses the tighter radical with actual support sizes.

Lean checks the rectangle-bit implication, the table relation between edges and forks, sizes and the numerical contradiction after the spectral bound. Direct sums, global charging by leaf pairs and the spectral inequality are written proofs.

## A   Every zero mixed-difference pattern

Row-major low-bit encoding. Number of entries, forks on both sides and slack.

     id  row patterns     ones   L   R slack
      0  000 000 000       0   0   0     0
    448  000 000 111       3   3   0     3
     56  000 111 000       3   3   0     3
    504  000 111 111       6   6   3    12
    292  001 001 001       3   0   3     3
    228  001 001 110       4   1   1     0
    284  001 110 001       4   1   1     0
    220  001 110 110       5   2   2     3
    146  010 010 010       3   0   3     3
    338  010 010 101       4   1   1     0
    170  010 101 010       4   1   1     0
    362  010 101 101       5   2   2     3
    438  011 011 011       6   3   6    12
    118  011 011 100       5   2   2     3
    398  011 100 011       5   2   2     3
     78  011 100 100       4   1   1     0
    433  100 011 011       5   2   2     3
    113  100 011 100       4   1   1     0
    393  100 100 011       4   1   1     0
     73  100 100 100       3   0   3     3
    149  101 010 010       4   1   1     0
    341  101 010 101       5   2   2     3
    173  101 101 010       5   2   2     3
    365  101 101 101       6   3   6    12
    291  110 001 001       4   1   1     0
    227  110 001 110       5   2   2     3
    283  110 110 001       5   2   2     3
    219  110 110 110       6   3   6    12
      7  111 000 000       3   3   0     3
    455  111 000 111       6   6   3    12
     63  111 111 000       6   6   3    12
    511  111 111 111       9   9   9    27

## B   Centred spectral bound

Second support fixed to 1521. Floor the radical before taking the integer lower bound.

        s     t     57 s t  radical   lower     gap
     1500  1521  130045500  21019227   33547   19867
     1510  1521  130912470  21028833   33811   20131
     1520  1521  131779440  21037635   34075   20395
     1530  1521  132646410  21045634   34339   20659
     1540  1521  133513380  21052831   34604   20924
     1550  1521  134380350  21059225   34869   21189
     1560  1521  135247320  21064819   35134   21454
     1570  1521  136114290  21069612   35399   21719
     1580  1521  136981260  21073606   35664   21984
     1590  1521  137848230  21076801   35930   22250
     1600  1521  138715200  21079196   36196   22516
     1610  1521  139582170  21080793   36462   22782
     1620  1521  140449140  21081591   36729   23049
     1630  1521  141316110  21081591   36996   23316
     1640  1521  142183080  21080793   37263   23583
     1650  1521  143050050  21079196   37530   23850
     1660  1521  143917020  21076801   37797   24117
     1670  1521  144783990  21073606   38065   24385
     1680  1521  145650960  21069612   38333   24653
     1690  1521  146517930  21064819   38601   24921
     1700  1521  147384900  21059225   38870   25190
     1710  1521  148251870  21052831   39139   25459
     1720  1521  149118840  21045634   39408   25728
     1730  1521  149985810  21037635   39677   25997
     1740  1521  150852780  21028833   39946   26266
     1750  1521  151719750  21019227   40216   26536
     1760  1521  152586720  21008815   40486   26806
     1770  1521  153453690  20997596   40756   27076
     1780  1521  154320660  20985569   41027   27347
     1790  1521  155187630  20972733   41297   27617
     1800  1521  156054600  20959086   41568   27888
     1810  1521  156921570  20944626   41840   28160
     1820  1521  157788540  20929353   42111   28431
     1830  1521  158655510  20913263   42383   28703
     1840  1521  159522480  20896355   42655   28975
     1850  1521  160389450  20878628   42927   29247
     1860  1521  161256420  20860079   43199   29519
     1870  1521  162123390  20840706   43472   29792
     1880  1521  162990360  20820506   43745   30065
     1890  1521  163857330  20799478   44018   30338
     1900  1521  164724300  20777618   44292   30612
     1910  1521  165591270  20754925   44566   30886
     1920  1521  166458240  20731394   44840   31160
     1930  1521  167325210  20707025   45114   31434
     1940  1521  168192180  20681812   45388   31708
     1950  1521  169059150  20655754   45663   31983
     1960  1521  169926120  20628848   45938   32258
     1970  1521  170793090  20601089   46213   32533
     1980  1521  171660060  20572475   46489   32809
     1990  1521  172527030  20543001   46765   33085
     2000  1521  173394000  20512665   47041   33361
     2010  1521  174260970  20481462   47317   33637
     2020  1521  175127940  20449388   47594   33914
     2030  1521  175994910  20416440   47871   34191
     2040  1521  176861880  20382613   48148   34468
     2050  1521  177728850  20347902   48425   34745
     2060  1521  178595820  20312303   48703   35023
     2070  1521  179462790  20275812   48981   35301
     2080  1521  180329760  20238423   49259   35579
     2090  1521  181196730  20200132   49538   35858
     2100  1521  182063700  20160934   49817   36137
     2110  1521  182930670  20120823   50096   36416
     2120  1521  183797640  20079793   50375   36695
     2130  1521  184664610  20037839   50655   36975
     2140  1521  185531580  19994956   50935   37255
     2150  1521  186398550  19951137   51215   37535
     2160  1521  187265520  19906376   51496   37816
     2170  1521  188132490  19860667   51776   38096
     2180  1521  188999460  19814003   52058   38378
     2190  1521  189866430  19766377   52339   38659
     2200  1521  190733400  19717782   52621   38941
     2210  1521  191600370  19668212   52903   39223
     2220  1521  192467340  19617659   53185   39505
     2230  1521  193334310  19566115   53468   39788
     2240  1521  194201280  19513572   53751   40071
     2250  1521  195068250  19460023   54034   40354
     2260  1521  195935220  19405458   54317   40637
     2270  1521  196802190  19349870   54601   40921
     2280  1521  197669160  19293249   54885   41205

