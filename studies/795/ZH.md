# 七个端点区间上的4532证书

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

全偶时，四倍偏差端点数加上四个度数尾部至少4532。每个区间只需四次混合检验。

## V　副本关联与零副本障碍

记 j13、j16、j19、j22 为第794篇四个尾部。若 s 至少1133，则四倍 s 已经足够。对较小的 s 使用以下七行，每行前两数为区间端点，后四数依次为四个门槛的失败前缀长。

       0 1080      61 78 105 152
    1081 1081      61 78 106 153
    1082 1084      61 79 106 154
    1085 1088      62 80 107 156
    1089 1095      62 81 109 159
    1096 1110      64 83 113 167
    1111 1135      67 88 120 180

对右端 t，第792篇的 G 为正且 x 倍 G 平方严格大于方差项。二倍 t 加每个前缀长都不超过3250。于是整个区间都排除相应前缀。

## 为什么使用左端

设左端为 l。第794篇中 s 加尾部的下界随 s 不降，所以每行只需把四个最大值中的 s 换成 l。首行四项为1171、1154、1127、1080，合计4532。

    4s+j13+j16+j19+j22 >= 4532

首行不能任意延长，因为第22度的允许删除数会增长。此证书不主张4532可取等。

## 核验范围

Lean 内核验证七组右端严格排除和左端费用，并证明其覆盖所需整数区间。

独立对每个区间中的全部整数执行四次有符号测试。最后两列给费用和最小严格差。

## 逐段最小间隙

独立对每个区间中的全部整数执行四次有符号测试。最后两列给费用和最小严格差。

      left  right    X13  X16  X19  X22    cost     minimum gap
         0   1080     61   78  105  152    4532      4436250000
      1081   1081     61   78  106  153    4532      5170425000
      1082   1084     61   79  106  154    4532      4027348000
      1085   1088     62   80  107  156    4532      2936804000
      1089   1095     62   81  109  159    4533      4449809000
      1096   1110     64   83  113  167    4532     12729236000
      1111   1135     67   88  120  180    4532      6459375000

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P795.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S795
    def test (t x k : Nat) : Prop :=
      let v := 2*t+x
      let G := 3250*(233-4*k)-115*v
      x <= 180  /\  v <= 3250  /\ 
        225*(3250-x)*(3250*(4*t+x)-v*v) < x*(G*G)
    instance (t x k : Nat) : Decidable (test t x k) := by unfold test; 
        infer_instance
    def good (l t a b c d : Nat) : Prop :=
      t <= 1135  /\  test t a 13  /\  test t b 16  /\  test t c 19  /\  test t d 22
          /\ 
      4532 <= max l (1232-a)+max l (1232-b)+max l (1232-c)+max l (1232-d)
    instance (l t a b c d : Nat) : Decidable (good l t a b c d) := by
      unfold good
      infer_instance
    theorem selectRow (s : Nat) (h : s < 1133) :
        exists  l t a b c d, l <= s  /\  s <= t  /\  good l t a b c d := by
      by_cases p : s <= 1080
      * exact <0,1080,61,78,105,152,by omega,p,by decide +kernel>
      by_cases q : s <= 1081
      * exact <1081,1081,61,78,106,153,by omega,q,by decide +kernel>
      by_cases r : s <= 1084
      * exact <1082,1084,61,79,106,154,by omega,r,by decide +kernel>
      by_cases u : s <= 1088
      * exact <1085,1088,62,80,107,156,by omega,u,by decide +kernel>
      by_cases v : s <= 1095
      * exact <1089,1095,62,81,109,159,by omega,v,by decide +kernel>
      by_cases w : s <= 1110
      * exact <1096,1110,64,83,113,167,by omega,w,by decide +kernel>
      exact <1111,1135,67,88,120,180,by omega,by omega,by decide +kernel>
    #print axioms selectRow
    end S795

