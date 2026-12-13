import SmallCheck
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Shortcuts.Cert

private theorem sumMono (n : Nat) (f g : Nat → Nat) (h : ∀ x,x<n → f x≤g x) :
    prefixSum n f≤prefixSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => exact Nat.add_le_add (ih (fun x hx=>h x (by omega))) (h n (by omega))

private theorem swapSum (n m : Nat) (F : Nat → Nat → Nat) :
    prefixSum n (fun x=>prefixSum m (F x))=prefixSum m (fun y=>prefixSum n (fun x=>F x y)) := by
  induction n with
  | zero => simp [prefixSum,prefix_const]
  | succ n ih => simp only [prefixSum,ih,prefix_plus]

private theorem symProduct (n : Nat) (A B : Nat → Nat) :
    sumPairs n (fun x y=>A x*B y+A y*B x)≤prefixSum n A*prefixSum n B := by
  let F (x y : Nat) := if x<y then A x*B y else 0
  let G (x y : Nat) := if x<y then A y*B x else 0
  let G' (x y : Nat) := G y x
  have split (x y : Nat) : (if x<y then A x*B y+A y*B x else 0)=F x y+G x y := by
    by_cases h:x<y <;> simp [F,G,h]
  unfold sumPairs
  simp only [split,prefix_plus]
  rw [swapSum n n G]
  change prefixSum n (fun x=>prefixSum n (F x))+prefixSum n (fun x=>prefixSum n (G' x))≤_
  rw [←prefix_plus]
  have row (x : Nat) : prefixSum n (F x)+prefixSum n (G' x)≤A x*prefixSum n B := by
    rw [←prefix_plus,←prefix_scale]
    apply sumMono;intro y _
    dsimp [F,G',G];split <;> split <;> omega
  have res:=sumMono n _ _ (fun x _=>row x)
  have eq : prefixSum n (fun x=>A x*prefixSum n B)=prefixSum n A*prefixSum n B := by
    rw [Nat.mul_comm,←prefix_scale];apply prefix_ext;intro i _;ac_rfl
  simpa only [eq] using res

private theorem sumPairs_plus (n : Nat) (f g : Nat → Nat → Nat) :
    sumPairs n (fun x y=>f x y+g x y)=sumPairs n f+sumPairs n g := by
  have eq (x y : Nat) : (if x<y then f x y+g x y else 0)=(if x<y then f x y else 0)+(if x<y then g x y else 0) := by split <;> simp
  unfold sumPairs;simp only [eq,prefix_plus]
private theorem sumPairs_mono (n : Nat) (f g : Nat → Nat → Nat) (h : ∀ x y,x<n → y<n → f x y≤g x y) :
    sumPairs n f≤sumPairs n g := by
  apply sumMono;intro x hx;apply sumMono;intro y hy
  by_cases xy:x<y <;> simp [xy,h x y hx hy]

def positive (x : Nat) := if 0<x then 1 else 0
private theorem minBound (x y : Nat) : min x y≤x*positive y ∧ min x y≤positive x*y := by
  by_cases hx:0<x <;> by_cases hy:0<y <;> simp [positive,hx,hy] <;> omega

def oneMetric (e : Raw) := relax path e.1 e.2
def marginFunctions (e f : Raw) (x : Nat) :=
  let d:=oneMetric e
  (d x f.2-d x f.1-1,d x f.1-d x f.2-1)
def marginalCap (n : Nat) (e f : Raw) :=
  let A:=fun x=>(marginFunctions e f x).1
  let B:=fun x=>(marginFunctions e f x).2
  min (prefixSum n A*prefixSum n (fun x=>positive (B x)))
      (prefixSum n (fun x=>positive (A x))*prefixSum n B)

theorem marginal_bound {n : Nat} (e f : Chord n) :
    (profile e f).joint≤chordGain e+marginalCap n (raw e) (raw f) := by
  let d:=oneMetric (raw e)
  let D:=relax d f.1.val f.2.val
  let A x:=(marginFunctions (raw e) (raw f) x).1
  let B x:=(marginFunctions (raw e) (raw f) x).2
  have ps (x y : Nat) : path x y=path y x := Nat.add_comm .. 
  have sym (x y : Nat) : d x y=d y x := by
    dsimp only [d,oneMetric,relax]
    rw [ps x y,ps x (raw e).1,ps x (raw e).2,ps (raw e).1 y,ps (raw e).2 y]
    omega
  have point (x y : Nat) (hx:x<n) (hy:y<n) :
      d x y≤D x y+min (A x) (B y)+min (A y) (B x) := by
    have tri:=(insertExact (pathExact n) e.1 e.2).triangle
    have a:=tri (⟨x,hx⟩ : Fin n) f.1 (⟨y,hy⟩ : Fin n)
    have b:=tri (⟨x,hx⟩ : Fin n) f.2 (⟨y,hy⟩ : Fin n)
    change d x y≤d x f.1.val+d f.1.val y at a
    change d x y≤d x f.2.val+d f.2.val y at b
    rw [sym f.1.val y] at a;rw [sym f.2.val y] at b
    change d x y≤min (d x y) (min (d x f.1.val+1+d f.2.val y) (d x f.2.val+1+d f.1.val y))+_+_
    rw [sym f.1.val y,sym f.2.val y]
    change _≤_+min (d x f.2.val-d x f.1.val-1) (d y f.1.val-d y f.2.val-1)+min (d y f.2.val-d y f.1.val-1) (d x f.1.val-d x f.2.val-1)
    omega
  have combine (P Q : Nat → Nat) (hp : ∀ x y,x<n → y<n → min (A x) (B y)≤P x*Q y) :
      sumPairs n d≤sumPairs n D+prefixSum n P*prefixSum n Q := by
    have t:=sumPairs_mono n d (fun x y=>D x y+(P x*Q y+P y*Q x)) (fun x y hx hy=>by
      have a:=point x y hx hy;have b:=hp x y hx hy;have c:=hp y x hy hx
      dsimp only;omega)
    rw [sumPairs_plus] at t;have bound:=symProduct n P Q;omega
  have one:=combine A (fun y=>positive (B y)) (fun x y _ _=>(minBound (A x) (B y)).1)
  have two:=combine (fun x=>positive (A x)) B (fun x y _ _=>(minBound (A x) (B y)).2)
  have old : total (relax pathDist e.1 e.2)=sumPairs n d := total_raw n d
  have newDist : total (bothDist e f)=sumPairs n D := total_raw n D
  change total (@pathDist n)-total (bothDist e f)≤(total (@pathDist n)-total (relax pathDist e.1 e.2))+_
  rw [old,newDist]
  change _≤_+min (prefixSum n A*prefixSum n (fun x=>positive (B x))) (prefixSum n (fun x=>positive (A x))*prefixSum n B)
  omega

#print axioms marginal_bound
end Shortcuts.Cert
