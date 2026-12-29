# 四段整数证书与2223的排除

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

对从零到2223的每个端点规模，给出一个门槛使第738篇严格分离成立。

## IV　全偶分支的谱与边界

设 b 至多2223，必有 s 至多2223。对给定 s 按下列分段选 k，分别取第736篇的 D、第737篇的 J 以及第738篇的 y,R,N。所有除法均向下取整。

    [0,1934] 9    [1935,2044] 7    [2045,2116] 6    [2117,2223] 5

为避免自然数截断改变符号，先检验中心门槛差与 R 的正性，起值则在加上全部正项后才扣去尾部与中心费用。正起值排除了最后减法发生截断的可能。

    2D <= 3250       J < 600       N <= 2yR
    N^2 > y(3250-y)p(D)

## 排除与边界

若真有这样的表族，实际 j 至多 J，因此 x 至少 y。第738篇把严格不等式传递到 x，违反第736篇。于是 b 至少2224。若把测试预算增至2224，s 为2112和2113时从四到九的门槛都失效。这只说明该测试的局限。

## 核验范围

Lean 内核枚举2224个参数值，同时检查除法前提、正性、单调区间和严格平方比较。

程序使用带符号整数，从原始费用式重算并搜索下一预算的未排除规模。

## 四段的最小间隙

程序使用带符号整数，从原始费用式重算并搜索下一预算的未排除规模。

      first   last   k   min y    argmin        least square gap
          0   1934   9     156      1933           870315669925
       1935   2044   7     312      2043           511293568500
       2045   2116   6     363      2115            34112718640
       2117   2223   5     388      2117          2679732066960

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P739.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S739
    def choose (s : Nat) := if s <= 1934 then 9 else if s <= 2044 then 7 else if s 
        <= 2116 then 6 else 5
    def budget (s k : Nat) := min s (min ((4446-s)/k) (4*(2223-s)/(k-3)))
    def valid (s : Nat) : Bool :=
      let k := choose s
      let V := 64*s*(3250-s)
      let g := 3250*(57-k)-57*s
      let D := 3250*V/(V+g*g)
      let y := 600-budget s k
      let p := V+64*D*(3250-D)+2*(3250*(k-1)+s)*D
      let R := 3250*(56-k)-57*(s+D)
      let N := R*y+3250*600*(k-3)-3250*(4*(2223-s)+(k-4)*D)
      decide (4 <= k  /\  k <= 9  /\  0 < g  /\  2*D <= 3250  /\  0 < y  /\ 
        0 < R  /\  0 < N  /\  N <= y*R+y*R  /\  y*(3250-y)*p < N*N)
    theorem scan : forall  i : Fin 2224, valid i.val = true := by decide +kernel
    #print axioms scan
    end S739

