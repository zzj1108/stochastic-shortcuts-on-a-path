import RareBlock
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Finset
noncomputable section
namespace PathLaw
def rare (b c : ℝ) (s : ℕ) := ind ((s:ℝ)^(1+b)*probability s≤c)
def countPairs (b c : ℝ) (n : ℕ) := ∑ i ∈ range n,
    (rare b c (size false i)+rare b c (size true i))
def lengthR (n : ℕ) := 2*(n:ℝ)

theorem rare_range (b c : ℝ) (s : ℕ) : 0≤rare b c s ∧ rare b c s≤1 := by
  unfold rare ind;split <;> norm_num
theorem relation (b : ℝ) (o : Bool) (i : ℕ) (h : 0<(size o i:ℝ)) :
    (size o i:ℝ)^(1+b)*probability (size o i) =
    scaled probability o i*(size o i:ℝ)^b := by
  unfold scaled;rw [Real.rpow_add h,Real.rpow_one];ring

theorem count_bounds {m n k : ℕ} (hm : m≤n) (half : n≤2*m) (hn : n≤2^k)
    (big : cutoff≤n) (large : 101*error≤n) {b c : ℝ} (hb : 0<b) (hc : 0<c)
    (small : c/(lengthR m)^b≤R) :
    let l := c/(lengthR n)^b
    let u := c/(lengthR m)^b
    2*((n:ℝ)-m)*(l/tailConstant)-2*blockErr k ≤ countPairs b c n-countPairs b c m ∧
    countPairs b c n-countPairs b c m ≤ 2*((n:ℝ)-m)*(u/tailConstant)+2*blockErr k := by
  let l := c/(lengthR n)^b
  let u := c/(lengthR m)^b
  have np : 0<n := Nat.lt_of_lt_of_le (by decide : 0<cutoff) big
  have mp : 0<m := by omega
  have p : 0<lengthR m := by unfold lengthR;positivity
  have q : lengthR m≤lengthR n := by unfold lengthR;gcongr
  have up : 0<u := by unfold u;positivity
  have lp : 0<l := by unfold l;have := p.trans_le q;positivity
  have lu : l≤u := div_le_div_of_nonneg_left hc.le (by positivity) (Real.rpow_le_rpow p.le q hb.le)
  have sz (o : Bool) (i : ℕ) (hi : i∈Ico m n) :
      lengthR m≤(size o i:ℝ) ∧ (size o i:ℝ)≤lengthR n := by
    have z := mem_Ico.mp hi
    unfold lengthR
    have lim : o.toNat<2 := by cases o <;> decide
    exact_mod_cast (show 2*m≤size o i ∧ size o i≤2*n by unfold size;omega)
  let f := fun (o : Bool) (i : ℕ) => rare b c (size o i)
  have low (o : Bool) : ((n:ℝ)-m)*branchMass (rows o) 1 l 0≤(∑ i∈Ico m n,f o i)+blockErr k := by
    apply block_one hm half hn big large o (lu.trans small) (Or.inl rfl) _ (fun i=>(rare_range ..).1)
    intro i hi h
    obtain ⟨a,z⟩ := sz o i hi
    have pos := p.trans_le a
    have v : scaled probability o i≤c/(size o i:ℝ)^b :=
      (show scaled probability o i≤l by linarith).trans
        (div_le_div_of_nonneg_left hc.le (by positivity) (Real.rpow_le_rpow pos.le z hb.le))
    unfold rare ind
    rw [relation b o i pos,if_pos ((le_div_iff₀ (by positivity)).mp v)]
  have high (o : Bool) : (∑ i∈Ico m n,f o i)≤((n:ℝ)-m)*branchMass (rows o) 1 u 0+blockErr k := by
    have w : ((n:ℝ)-m)*branchMass (rows o) (-1) u 0 ≤
        (∑ i∈Ico m n,(1-f o i))+blockErr k := by
      apply block_one hm half hn big large o small (Or.inr rfl) _
        (fun i=>sub_nonneg.mpr (rare_range ..).2)
      intro i hi h
      obtain ⟨a,_⟩ := sz o i hi
      have pos := p.trans_le a
      have v : c/(size o i:ℝ)^b < scaled probability o i :=
        lt_of_le_of_lt (div_le_div_of_nonneg_left hc.le (by positivity)
          (Real.rpow_le_rpow p.le a hb.le)) (show u<scaled probability o i by linarith)
      unfold rare ind
      rw [relation b o i pos,if_neg (not_le.mpr ((div_lt_iff₀ (by positivity)).mp v)),sub_zero]
    rw [sum_sub_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hm,mul_one] at w
    have h := total_mass (spans o) (admissible_small (y:=u) small o)
    have g := congrArg (fun s : ℝ => ((n:ℝ)-m)*s) h
    dsimp only at g
    linarith only [g,w]
  have a : (branchMass (rows false) 1 l 0+branchMass (rows true) 1 l 0)/2=l/tailConstant :=
    small_cdf lp.le (lu.trans small)
  have z : (branchMass (rows false) 1 u 0+branchMass (rows true) 1 u 0)/2=u/tailConstant :=
    small_cdf up.le small
  change 2*((n:ℝ)-m)*(l/tailConstant)-2*blockErr k ≤ countPairs b c n-countPairs b c m ∧
    countPairs b c n-countPairs b c m ≤ 2*((n:ℝ)-m)*(u/tailConstant)+2*blockErr k
  unfold countPairs
  rw [←sum_Ico_eq_sub _ hm,sum_add_distrib,←a,←z]
  change _≤ (∑ i∈Ico m n,f false i)+(∑ i∈Ico m n,f true i) ∧
    (∑ i∈Ico m n,f false i)+(∑ i∈Ico m n,f true i)≤_
  constructor
  · linarith only [low false,low true]
  · linarith only [high false,high true]
#print axioms count_bounds
end PathLaw
