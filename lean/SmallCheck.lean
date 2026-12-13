import FiniteMargin
import Envelope
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Shortcuts.Cert
abbrev Raw := Nat × Nat
def raw {n : Nat} (e : Chord n) : Raw := (e.1.val,e.2.val)
def path (x y : Nat) := x-y+(y-x)
def rawCost (e q : Raw) := path e.1 q.1+path e.2 q.2
def value (n : Nat) (e : Raw) :=
  let a:=e.1;let k:=e.2-a;let r:=n-1-e.2
  a*r*(k-1)+(a+r)*wingVal k+coreVal k

theorem value_eq {n : Nat} (e : Chord n) (leg : legalSingle e) : value n (raw e)=chordGain e := by
  have g:=singleGain_formula e.1 e.2 (by unfold legalSingle at leg;change e.1.val≤e.2.val;omega)
  simpa only [value,raw,(fastTerms _).1,(fastTerms _).2,chordGain] using g.symm

def sumPairs (n : Nat) (d : Nat → Nat → Nat) :=
  prefixSum n (fun x=>prefixSum n (fun y=>if x<y then d x y else 0))
theorem total_raw (n : Nat) (d : Nat → Nat → Nat) :
    total (fun x y : Fin n => d x.val y.val)=sumPairs n d := by
  let t (x y : Nat) := if x<y then d x y else 0
  change ((List.finRange n).map (fun x=>((List.finRange n).map (fun y=>t x.val y.val)).sum)).sum=_
  have inner (x : Fin n) := fin_to_prefix n (t x.val)
  simp only [inner]
  exact fin_to_prefix n (fun x=>prefixSum n (t x))

def rawJoint (n W : Nat) (e f : Raw) :=
  W-sumPairs n (relax (relax path e.1 e.2) f.1 f.2)
theorem joint_eq {n W : Nat} (w : W=total (@pathDist n)) (e f : Chord n) :
    rawJoint n W (raw e) (raw f)=(profile e f).joint := by
  unfold rawJoint
  rw [←total_raw,w]
  rfl
def edgeList (n : Nat) : List Raw :=
  (List.range n).flatMap fun a => ((List.range n).filter fun b=>a+1<b).map (a,·)
theorem inEdges {n : Nat} (e : Chord n) (h : legalSingle e) : raw e∈edgeList n := by
  apply List.mem_flatMap.mpr
  refine ⟨e.1.val,List.mem_range.mpr e.1.isLt,List.mem_map.mpr ⟨e.2.val,?_,rfl⟩⟩
  simp [e.2.isLt];exact h

structure Sample where
  n : Nat
  q : Raw
  M : Nat
  W : Nat
  S : Nat
  T : Nat
  L : Nat
  H : Nat
def Sample.goal (a : Sample) := a.H*a.S+a.L*a.T
def Sample.skip (a : Sample) (e : Raw) :=
  let s:=value a.n e+a.M
  decide (s≤a.S ∧ a.H*s+a.L*a.W≤a.goal)
def Sample.compare (a : Sample) (e f : Raw) :=
  let s := value a.n e+value a.n f
  let upper := min a.W (a.M+(a.n*(a.n-1)/2)*(rawCost e a.q+rawCost f a.q))
  decide (s≤a.S) && (decide (a.H*s+a.L*upper≤a.goal) ||
    decide (a.H*s+a.L*rawJoint a.n a.W e f≤a.goal))
def Sample.row (a : Sample) (e : Raw) :=
  a.skip e || (edgeList a.n).all fun f =>
    e==f || (e.1*a.n+e.2>f.1*a.n+f.2) || a.skip f || a.compare e f

theorem row_sound (a : Sample) (q : Chord a.n) (qr : raw q=a.q)
    (hm : chordGain q=a.M) (hw : total (@pathDist a.n)=a.W)
    (cap : ∀ i : Chord a.n,legalSingle i → chordGain i≤a.M)
    (checked : ∀ e : Raw,e∈edgeList a.n → a.row e=true)
    (e f : Chord a.n) (leg : valid e f=true) :
    (profile e f).solo≤a.S ∧ score (profile e f) a.L a.H≤a.goal := by
  have ordered (i j : Chord a.n) (vi : legalSingle i) (vj : legalSingle j) (ne : i≠j)
      (ord : (raw i).1*a.n+(raw i).2≤(raw j).1*a.n+(raw j).2) :
      (profile i j).solo≤a.S ∧ score (profile i j) a.L a.H≤a.goal := by
    have ge:=value_eq i vi;have gf:=value_eq j vj
    have ji:=joint_eq hw.symm i j
    have ss:=singles i j
    have cj : (profile i j).joint≤a.W := by rw [←hw];exact Nat.sub_le _ _
    have hd:=sharp_total q i j
    change (profile i j).joint≤chordGain q+(a.n*(a.n-1)/2)*(rawCost (raw i) (raw q)+rawCost (raw j) (raw q)) at hd
    rw [qr,hm] at hd
    have skip (h : a.skip (raw i)=true ∨ a.skip (raw j)=true) :
        (profile i j).solo≤a.S ∧ score (profile i j) a.L a.H≤a.goal := by
      have ci:=cap i vi;have cf:=cap j vj
      rcases h with h|h <;> simp only [Sample.skip,decide_eq_true_eq,ge,gf] at h
      · have le : (profile i j).solo≤chordGain i+a.M := by omega
        exact ⟨by omega,Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ le) (Nat.mul_le_mul_left _ cj)) h.2⟩
      · have le : (profile i j).solo≤chordGain j+a.M := by omega
        exact ⟨by omega,Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ le) (Nat.mul_le_mul_left _ cj)) h.2⟩
    have rr:=checked _ (inEdges i vi)
    simp only [Sample.row,Bool.or_eq_true,List.all_eq_true] at rr
    rcases rr with h|rr
    · exact skip (Or.inl h)
    have c:=rr _ (inEdges j vj)
    have rn : raw i≠raw j := by
      intro eq;exact ne (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq)))
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at c
    rcases c with ((eq|bad)|h)|cmp
    · contradiction
    · omega
    · exact skip (Or.inr h)
    · simp only [Sample.compare,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,ge,gf,ji] at cmp
      refine ⟨by omega,?_⟩
      change a.H*(profile i j).solo+a.L*(profile i j).joint≤a.goal
      rw [ss]
      rcases cmp.2 with bound|bound
      · have u : (profile i j).joint≤min a.W (a.M+_) := Nat.le_min.mpr ⟨cj,hd⟩
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ u) _) bound
      · exact bound
  obtain ⟨he,hf,ne⟩ := (valid_iff ..).mp leg
  by_cases ord : (raw e).1*a.n+(raw e).2≤(raw f).1*a.n+(raw f).2
  · exact ordered e f he hf ne ord
  · rw [profile_swap];exact ordered f e hf he (Ne.symm ne) (by omega)

def Sample.start (a : Sample) (i : Nat) :=
  (List.range a.n).all fun j => decide (j≤i+1) || a.row (i,j)
theorem from_starts (a : Sample) (all : (List.range a.n).all a.start=true)
    (e : Raw) (he : e∈edgeList a.n) : a.row e=true := by
  rcases e with ⟨i,j⟩
  unfold edgeList at he
  obtain ⟨x,m,f⟩ := List.mem_flatMap.mp he
  obtain ⟨y,fy,eq⟩ := List.mem_map.mp f
  cases eq
  have h:=List.mem_filter.mp fy
  have v:=List.all_eq_true.mp all i m
  have z:=List.all_eq_true.mp v j h.1
  simp only [Bool.or_eq_true,decide_eq_true_eq] at z
  have ok : i+1<j := of_decide_eq_true h.2
  rcases z with t|t
  · omega
  · exact t
theorem max_from_list (a : Sample) (pass : (edgeList a.n).all (fun x=>decide (value a.n x≤a.M))=true)
    (i : Chord a.n) (h : legalSingle i) : chordGain i≤a.M := by
  have p:=List.all_eq_true.mp pass (raw i) (inEdges i h)
  simpa only [decide_eq_true_eq,value_eq i h] using p
theorem makeSmall (a : Sample) (q e f g h : Chord a.n)
    (qr : raw q=a.q) (mq : chordGain q=a.M) (w : total (@pathDist a.n)=a.W)
    (m : (edgeList a.n).all (fun x=>decide (value a.n x≤a.M))=true)
    (all : (List.range a.n).all a.start=true)
    (v0 : valid e f=true) (v1 : valid g h=true) (p : profile e f=⟨a.S,a.T⟩)
    (p1 : (profile g h).solo+a.L=a.S ∧ (profile g h).joint=a.T+a.H) (pos : 0<a.L ∧ 0<a.H) :
    FirstCertificate a.n (profile e f) (profile g h) a.L a.H := by
  refine ⟨pos,⟨e,f,v0,rfl⟩,⟨g,h,v1,rfl⟩,?_,?_,?_⟩
  · rw [p];exact p1.1.symm
  · rw [p];exact p1.2
  · intro x y v;rw [p];exact row_sound a q qr mq w (max_from_list a m) (from_starts a all) x y v

end Shortcuts.Cert

