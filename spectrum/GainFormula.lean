import FiniteChecks
set_option autoImplicit false
namespace Shortcuts

-- A finite sum over 0,...,n-1. All summation identities are kernel proofs.
def prefixSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => prefixSum n f + f n

theorem prefix_ext {n : Nat} {f g : Nat → Nat} (h : ∀ i, i<n → f i = g i) :
    prefixSum n f = prefixSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefixSum]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem prefix_const (n c : Nat) : prefixSum n (fun _ => c)=n*c := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => simp [prefixSum,ih,Nat.succ_mul]

theorem prefix_plus (n : Nat) (f g : Nat → Nat) :
    prefixSum n (fun i => f i+g i)=prefixSum n f+prefixSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefixSum,ih]; omega

theorem prefix_scale (n c : Nat) (f : Nat → Nat) :
    prefixSum n (fun i => c*f i)=c*prefixSum n f := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => simp [prefixSum,ih,Nat.mul_add]

theorem prefix_split (a b : Nat) (f : Nat → Nat) :
    prefixSum (a+b) f = prefixSum a f + prefixSum b (fun i => f (a+i)) := by
  induction b with
  | zero => simp [prefixSum]
  | succ b ih =>
    change prefixSum (a+b) f+f (a+b) = prefixSum a f+(prefixSum b _+f (a+b))
    rw [ih]; omega

theorem prefix_head (n : Nat) (f : Nat → Nat) :
    prefixSum (n+1) f=f 0+prefixSum n (fun i => f (i+1)) := by
  simpa [prefixSum,Nat.add_comm] using prefix_split 1 n f

theorem prefix_rev (n : Nat) (f : Nat → Nat) :
    prefixSum n (fun i => f (n-1-i))=prefixSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [prefix_head]
    simp only [Nat.succ_sub_one,Nat.sub_zero]
    have eq : (fun i => f (n-(i+1))) = (fun i => f (n-1-i)) := by
      funext i; congr 1; omega
    rw [eq,ih]; simp [prefixSum,Nat.add_comm]

theorem fin_to_prefix (n : Nat) (f : Nat → Nat) :
    ((List.finRange n).map (fun i => f i.val)).sum = prefixSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.sum_cons,List.map_map,prefix_head]
    change f 0 + ((List.finRange n).map (fun i => f (i.val+1))).sum = _
    rw [ih (fun i => f (i+1))]

def tent (k u v : Nat) := k-1-2*(u+v)
def wing : Nat → Nat
  | 0 | 1 => 0
  | k+2 => k+1+wing k
def interior : Nat → Nat
  | 0 | 1 => 0
  | k+2 => wing (k+2)+interior k

theorem sum_tip (N k : Nat) (h : k≤N+1) :
    prefixSum N (fun i => k-1-2*i)=wing k := by
  induction N generalizing k with
  | zero => obtain hz|ho : k=0 ∨ k=1 := by omega
            all_goals subst k; rfl
  | succ N ih =>
    rw [prefix_head]
    cases k with
    | zero => simp [wing,prefix_const]
    | succ k =>
      cases k with
      | zero => simp [wing,prefix_const]
      | succ k =>
        have eq : (fun i => k+2-1-2*(i+1))=(fun i : Nat => k-1-2*i) := by
          funext i; omega
        change (k+2-1-2*0) + prefixSum N (fun i => k+2-1-2*(i+1))=_
        rw [eq,ih k (by omega)]
        simp [wing]

theorem sum_wings (N k : Nat) (h : k≤N+1) :
    prefixSum N (fun i => wing (k-2*i))=interior k := by
  induction N generalizing k with
  | zero => obtain hz|ho : k=0 ∨ k=1 := by omega
            all_goals subst k; rfl
  | succ N ih =>
    rw [prefix_head]
    cases k with
    | zero => simp [wing,interior,prefix_const]
    | succ k =>
      cases k with
      | zero =>
        have eq : (fun i : Nat => wing (1-2*(i+1)))=(fun _ => 0) := by
          funext i; rw [show 1-2*(i+1)=0 by omega]; rfl
        change wing (1-2*0)+prefixSum N (fun i => wing (1-2*(i+1)))=_
        simp [eq,wing,interior,prefix_const]
      | succ k =>
        have eq : (fun i => wing (k+2-2*(i+1)))=(fun i : Nat => wing (k-2*i)) := by
          funext i; congr 1; omega
        change wing (k+2-2*0)+prefixSum N (fun i => wing (k+2-2*(i+1)))=_
        rw [eq,ih k (by omega)]
        simp [interior]

theorem prefix_clamp (n a : Nat) (h : a≤n) (f : Nat → Nat) :
    prefixSum n (fun i => f (i-a)) = a*f 0 + prefixSum (n-a) f := by
  conv => lhs; rw [show n=a+(n-a) by omega, prefix_split]
  have h₁ : prefixSum a (fun i => f (i-a)) = prefixSum a (fun _ => f 0) :=
    prefix_ext (fun i hi => by rw [show i-a=0 by omega])
  rw [h₁,prefix_const]
  congr 1
  apply prefix_ext; intro i _; congr 1; omega

theorem tent_row (N k u : Nat) (h : k≤N+1) :
    prefixSum N (fun j => tent k u j) = wing (k-2*u) := by
  have eq : (fun j => tent k u j)=(fun j : Nat => (k-2*u)-1-2*j) := by
    funext j; unfold tent; omega
  rw [eq,sum_tip _ _ (by omega)]

theorem pair_tent (n a b : Nat) (ha : a≤b) (hb : b<n) :
    let k := b-a
    let r := n-1-b
    prefixSum n (fun x => prefixSum n (fun y => tent k (x-a) (b-y))) =
      a*r*(k-1)+(a+r)*wing k+interior k := by
  dsimp only
  let k := b-a
  let r := n-1-b
  have hrow (u : Nat) :
      prefixSum n (fun y => tent k u (b-y)) =
        r*tent k u 0 + wing (k-2*u) := by
    rw [←prefix_rev]
    have heq : prefixSum n (fun i => tent k u (b-(n-1-i))) =
        prefixSum n (fun i => tent k u (i-r)) :=
      prefix_ext (fun i hi => by congr 1; dsimp [r]; omega)
    rw [heq,prefix_clamp n r (by dsimp [r]; omega),tent_row]
    dsimp [k,r]; omega
  change prefixSum n (fun x => prefixSum n (fun y => tent k (x-a) (b-y)))=_
  simp only [hrow]
  rw [prefix_clamp n a (by omega) (fun u => r*tent k u 0 + wing (k-2*u))]
  rw [prefix_plus,prefix_scale]
  have he : (fun i => tent k i 0)=(fun i : Nat => k-1-2*i) := by simp [tent]
  rw [he,sum_tip _ _ (by dsimp [k]; omega),sum_wings _ _ (by dsimp [k]; omega)]
  simp only [tent,Nat.zero_add,Nat.mul_zero,Nat.sub_zero,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  dsimp [k,r]; omega

def singleGain {n : Nat} (a b : Fin n) :=
  total (@pathDist n) - total (relax pathDist a b)

theorem singleGain_formula {n : Nat} (a b : Fin n) (hab : a≤b) :
    let k := b.val-a.val
    let r := n-1-b.val
    singleGain a b = a.val*r*(k-1)+(a.val+r)*wing k+interior k := by
  have point (x y : Fin n) :
      (if x<y then pathDist x y else 0) =
        (if x<y then relax pathDist a b x y else 0)+
        tent (b.val-a.val) (x.val-a.val) (b.val-y.val) := by
    have h : a.val≤b.val := hab
    by_cases hxy : x<y
    · simp only [if_pos hxy]; have h' : x.val<y.val := hxy
      simp only [relax,pathDist,tent]; omega
    · simp only [if_neg hxy,Nat.zero_add]; have h' : y.val≤x.val := by omega
      unfold tent; omega
  have listAdd {α : Type} (l : List α) (f g : α → Nat) :
      (l.map (fun x => f x+g x)).sum=(l.map f).sum+(l.map g).sum := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  have base : total (@pathDist n) = total (relax pathDist a b) +
      prefixSum n (fun x => prefixSum n (fun y => tent (b.val-a.val) (x-a.val) (b.val-y))) := by
    unfold total
    simp only [point,listAdd]
    congr 1
    have row (x : Fin n) := fin_to_prefix n (fun y => tent (b.val-a.val) (x.val-a.val) (b.val-y))
    simp only [row]
    exact fin_to_prefix n (fun x => prefixSum n (fun y => tent (b.val-a.val) (x-a.val) (b.val-y)))
  unfold singleGain
  rw [base,Nat.add_sub_cancel_left]
  exact pair_tent _ _ _ hab b.isLt

#print axioms singleGain_formula
end Shortcuts
