# 大支撑的两次矩估计与截断

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

零方向且 P 加 m 至多141时，活动支撑至多360点。若达到319点，所有六重以下及六重轻点的伙伴并至多七点。

## V　副本下界与零副本检验

设 N 等于 P 加 m。先取第698篇的伙伴集，大小 w，仅由干净且真实关联至多三次的活动点生成。每点要么由副本覆盖，要么是奇修正端点。分摊式给

    u <= 10N       12u <= 30N+12w       u <= 352+w

若 u 至少409，由第749篇的二阶矩估计，每个伙伴至少有40个活动邻点。对 U 上通向伙伴集的度 j，平方和至多 w 平方加56w。柯西不等式给

    1600w <= uw+56u

依次取 u 至多1410、767、403即可矛盾。319至408时生成点只能六重，伙伴至少见52个活动点，九个这样的伙伴要求432个位置。因此 w 至多八，u 至多360。

## 更换生成集

改为由所有二、四、六重列生成 W，不要求干净。八个伙伴需要416减28个位置，故新集合至多七点。这里没有把原分摊式用于扩大后的生成集。

## 核验范围

Lean 验证反馈上界与小支撑的伙伴容量。

在409以上用可用的支撑上限重新限制伙伴数。

## 支撑上限的回代

在409以上用可用的支撑上限重新限制伙伴数。

        u cap   denominator   w cap    next u
         1410           190     415       767
          767           833      51       403

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P846.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S846
    theorem iterate (u w : Nat) (p : u <= 1410) (q : 12*u <= 4230+12*w)
        (a : 409 <= u  ->  1600*w <= u*w+56*u)
        (b : 319 <= u  ->  u <= 408  ->  w <= 8) : u <= 360 := by
      by_cases h : 409 <= u
      * have c := a h
        have d := Nat.mul_le_mul_right w p
        have e : u <= 767 := by omega
        have f := Nat.mul_le_mul_right w e
        omega
      * omega
    theorem newSet (u v : Nat) (a : u <= 360) (b : 8 <= v  ->  388 <= u) :
        v <= 7 := by omega
    #print axioms iterate
    #print axioms newSet
    end S846

