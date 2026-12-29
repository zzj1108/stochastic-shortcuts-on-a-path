# 两层邻点计费排除720张以内的非零奇表

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

我们证明第665篇的奇表下界可由464提高到722。关键是在覆盖外方向图的两层展开中，同时保留最轻邻点的度数和第一层额外的度数贡献。两条独立成本的较大者至少726，超过可用的720。

## 1　从一张图的覆盖到另一个消去式

反设奇表图 H 的边数 B 正且至多720。由第677篇，取大小 w 至多19的顶点覆盖 W。令 L 为补集。方向矩阵 D 等于 AH 在原图边上的限制。第660篇的非零割至少需要1425张表，按 H 的端点计费同样成立，故 D 对称。

记 J 为 D 在 L 上的诱导图。每条 J 边的两个方向各需一条 H 跨边。该跨边在 L 的端点及其唯一中心确定被收费的方向，故若 J 有 h 条边则二倍 h 至多 B。

由第655篇，下式左侧在远离 W 的点对上消失。每个 J 活动点有 W 邻点，故右侧的单位阵项也可在这些行和活动列上去掉。

    H+AH+HA=(I+A)D(I+A)       T J T^t=0

T 是 A 在上述行和列的限制。每列至多损失 w 个位置，核距离至少58减 w。对活动点 x，每个 J 邻点必须邻接一个 W 点。所选 W 点彼此不同且不邻接 x，否则出现四圈或三角形。x 另有自己的 W 邻点，所以 J 的最大度至多18。

## 2　最轻邻点决定第二层

若 J 非空，取最小正度 d 的根。在第一层 d 个点中选取度最小者，记其度为 l。第661篇的乘积式给出第一项。每个第一层点还向下产生至少 l 减一名新点，因无三角形和四圈，这些新点全部不同。

    2h >= (39-d)(39-l)+l
    2h >= d(1+dl)+d(l-d)

第二式先给全部至少一加 dl 个活动点各记 d，再给第一层每点补到 l。没有重复计算，因为补的是度数差。只用最小度而丢掉这笔补差会削弱门槛。

## 3　有限最小值与消失

对一至18的 d 及不小于它且至多18的 l，两个下界较大者的最小值为726，在 d 为六、l 为18时达到。此时乘积项为711，树项为726。故 J 必空。

W 因此同时覆盖 H 与 D。第665篇的共同覆盖刚性适用，得 H 为零，与假设矛盾。B 为偶，故正值至少722。726是辅助图的度数预算，不能直接当成最终奇表下界。

## 4　复核

Lean 核验树计费、距离缩小、全部有序度数选择及偶数进位。程序另扫描不同覆盖大小，展示二十点时这一估计已不足。矩阵截取及覆盖刚性依赖第一节与第663至665篇。

## 逐覆盖大小的必要成本

末行越过十九点，显示本次数值证书的边界。

       w    g    d    l    tree    prod   floor
       2   56    1    1       2    3026    3026
       3   55    2    2      10    2811    2811
       4   54    3    3      30    2604    2604
       5   53    4    4      68    2405    2405
       6   52    5    5     130    2214    2214
       7   51    6    6     222    2031    2031
       8   50    7    7     350    1856    1856
       9   49    8    8     520    1689    1689
      10   48    9    9     738    1530    1530
      11   47   10   10    1010    1379    1379
      12   46   10   11    1120    1271    1271
      13   45    9   12    1008    1200    1200
      14   44    9   13    1098    1098    1098
      15   43    8   14     952    1029    1029
      16   42    7   15     798     960     960
      17   41    7   16     854     866     866
      18   40    6   17     684     799     799
      19   39    6   18     726     711     726
      20   38    5   19     550     646     646

## 边界层的所有最小度

同时使用邻点额外度数和两层展开。

       d     l    prod    tree   floor     gap
       1    18     816      36     816      96
       2    18     795     106     795      75
       3    18     774     210     774      54
       4    18     753     348     753      33
       5    18     732     520     732      12
       6    18     711     726     726       6
       7    15     783     798     798      78
       8    12     849     808     849     129
       9    10     880     828     880     160
      10    10     851    1010    1010     290
      11    11     795    1342    1342     622
      12    12     741    1740    1740    1020
      13    13     689    2210    2210    1490
      14    14     639    2758    2758    2038
      15    15     591    3390    3390    2670
      16    16     545    4112    4112    3392
      17    17     501    4930    4930    4210
      18    18     459    5850    5850    5130

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P678.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S678
    def productCost (d l : Nat) := (39-d)*(39-l)+l
    def treeCost (d l : Nat) := d*(1+d*l)+d*(l-d)
    theorem tree (s d l total : Nat)
        (a : 1+d*l <= s) (b : s*d + d*(l-d) <= total) :
        treeCost d l <= total := by
      unfold treeCost
      have h := Nat.mul_le_mul_left d a
      rw [Nat.mul_comm s d] at b
      have v : d*(l-d) <= d*l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    theorem comparison (d l g : Nat) (a : 39 <= g) :
        productCost d l <= (g-d)*(g-l)+l := by
      exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le_sub_right a d)
        (Nat.sub_le_sub_right a l)) l
    theorem scan : forall  i j : Fin 18,
        let d := i.val+1
        let l := j.val+1
        l < d  \/  726 <= productCost d l  \/  726 <= treeCost d l := by decide 
        +kernel
    theorem impossible (d l total : Nat)
        (a : 1 <= d) (b : d <= l) (c : l <= 18)
        (p : productCost d l <= total) (t : treeCost d l <= total)
        (cap : total <= 720) : False := by
      have r := scan <d-1,by omega> <l-1,by omega>
      change l-1+1 < d-1+1  \/  726 <= productCost (d-1+1) (l-1+1)  \/ 
        726 <= treeCost (d-1+1) (l-1+1) at r
      rw [Nat.sub_add_cancel a,Nat.sub_add_cancel (show 1 <= l by omega)] at r
      omega
    theorem nextEven (b : Nat) (h : b%2=0) (x : 720 < b) : 722 <= b := by omega
    #print axioms tree
    #print axioms comparison
    #print axioms scan
    #print axioms impossible
    #print axioms nextEven
    end S678

