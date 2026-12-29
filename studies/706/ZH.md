# 覆盖乘积式的等号与稳定余量

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

超出覆盖乘积的边数精确分成三项。由此得到等号分类，以及短支撑下的完整行重合判据。

## I　矩形消去与小覆盖

令 W 是第704篇的重侧，大小 w，L 是轻侧。对 i 属于 W，第702篇的核字 K_i 重量为 g 加 r_i，在 W 中缺少 a_i 个坐标。令 e 为 W 内部边数。直接数交叉边给出

    t-w(g-w) = e + sum_i r_i + sum_i a_i

称 r_i 与 a_i 都为零的行为完整行。若右端为 s，至少 w 减 s 行完整。任意两完整行在 W 的读数均为一，故它们之间没有 J 边。

## 等号到底意味着什么

等号要求全部核字都是含 W 的最小重量字。反之任选这样一族，由第702篇形成 J。各重度恰为 g 减 w，各外部度最多 w，重侧恰好恢复。不同核字在 L 上可以不同，不能直接认定图是完全二部图。

若另知 L 中有 s 个活动点，则完整行在这 s 个坐标上各有 g 减 w 个一。两个不同完整行的距离至少 g，故当二倍 s 小于三倍 g 减二倍 w 时它们必相同。此时每个被选的外部坐标重复出现于所有完整行。

## 核验范围

Lean 核验逐行分解、总量传递及完整行的距离估计。

以840条边为预算，计算各重侧规模的最坏缺损数和保证完整的行数。

## 余量与未受损行

以840条边为预算，计算各重侧规模的最坏缺损数和保证完整的行数。

      w   minimum    surplus    intact
      1        57        783         0
      2       112        728         0
      3       165        675         0
      4       216        624         0
      5       265        575         0
      6       312        528         0
      7       357        483         0
      8       400        440         0
      9       441        399         0
     10       480        360         0
     11       517        323         0
     12       552        288         0
     13       585        255         0
     14       616        224         0
     15       645        195         0
     16       672        168         0
     17       697        143         0
     18       720        120         0
     19       741         99         0
     20       760         80         0
     21       777         63         0
     22       792         48         0
     23       805         35         0
     24       816         24         0
     25       825         15        10
     26       832          8        18
     27       837          3        24
     28       840          0        28

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P706.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S706
    theorem row (w g r a i c : Nat) (w0 : w <= g)
        (h : i+c=g+r) (q : i+a=w) : c=g-w+r+a := by omega
    theorem add (xs : List Nat) (b : Nat) :
        (xs.map (fun x => b+x)).sum = xs.length*b+xs.sum := by
      induction xs with
      | nil => simp
      | cons a t ih => simp only [List.map_cons,List.sum_cons,List.length_cons,
          Nat.succ_mul,ih]; omega
    theorem coincide (g w s d : Nat) (h : 2*s+2*w < 3*g)
        (u : 2*(g-w)+d <= 2*s) (p : d=0  \/  g <= d) : d=0 := by omega
    #print axioms row
    #print axioms add
    #print axioms coincide
    end S706

