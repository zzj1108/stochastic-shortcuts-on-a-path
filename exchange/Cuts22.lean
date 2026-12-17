import Extension
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

def gdist (es : Net n) (i j : Fin n) := dist es i.val j.val

theorem symm (es : Net n) (i j : ℕ) : dist es i j = dist es j i := by
  induction es generalizing i j with
  | nil => simp only [dist];omega
  | cons e es ih =>
    simp only [dist]
    rw [ih i j,ih i e.1.val,ih i e.2.val,ih e.1.val j,ih e.2.val j]
    omega

theorem tri (es : Net n) (a b c : Fin n) :
    gdist es a c ≤ gdist es a b + gdist es b c :=
  (shortest es a c).2 _ (((shortest es a b).1).join (shortest es b c).1)

theorem less_dist {es fs : Net n} (h : ∀ e∈es, e∈fs) (a b : Fin n) :
    gdist fs a b ≤ gdist es a b :=
  (shortest fs a b).2 _ ((shortest es a b).1.mapEdges (sublinks h))

theorem backbone (es : Net n) (a b : Fin n) :
    gdist es a b ≤ a.val-b.val+(b.val-a.val) :=
  less_dist (es:=[]) (by simp) a b

def residual (e : Chord n) (es : Net n) := gdist es e.1 e.2
def side (e : Chord n) (es : Net n) (i : ℕ) : Bool :=
  decide (dist es i e.1.val < dist es i e.2.val)
def fall (e : Chord n) (es : Net n) (i j : ℕ) := dist es i j - dist (e::es) i j
def marginal (e : Chord n) (es : Net n) := saving (e::es)-saving es

theorem pair_bound (e : Chord n) (es : Net n) {i j : ℕ} (hi : i<n) (hj : j<n) :
    fall e es i j ≤ if side e es i=side e es j then 0 else residual e es-1 := by
  let a : Fin n := ⟨i,hi⟩
  let b : Fin n := ⟨j,hj⟩
  have h:=tri es a e.1 b
  have k:=tri es a e.2 b
  have u:=tri es e.1 e.2 b
  have v:=tri es e.2 e.1 b
  simp only [gdist,a,b] at h k u v
  rw [symm es e.2.val e.1.val] at v
  simp only [fall,dist,side,residual,gdist]
  rw [symm es j e.1.val,symm es j e.2.val]
  split <;> simp_all only [decide_eq_decide] <;> omega

def cross (f : ℕ→Bool) (m : ℕ) := agg m fun j=>agg j fun i=>if f i=f j then 0 else 1
def countSide (f : ℕ→Bool) (m : ℕ) := agg m fun i=>if f i then 1 else 0
theorem split_count (f : ℕ→Bool) (m : ℕ) :
    countSide f m+agg m (fun i=>if f i then 0 else 1)=m := by
  unfold countSide
  induction m with
  | zero => simp [agg]
  | succ m ih => rw [agg_next,agg_next];cases f m <;> simp <;> omega

theorem cut_size (f : ℕ→Bool) (m : ℕ) :
    cross f m+countSide f m^2=countSide f m*m := by
  unfold cross countSide
  induction m with
  | zero => simp [agg]
  | succ m ih =>
    rw [agg_next,agg_next]
    have a:=split_count f m
    unfold countSide at a
    cases f m with
    | true => simp only [if_true];nlinarith
    | false =>
      have h : (fun i=>if f i=false then 0 else 1)=(fun i=>if f i then 1 else 0 : ℕ→ℕ) := by
        funext i;cases f i <;> rfl
      rw [h]
      simp only [Bool.false_eq_true,if_false]
      nlinarith

theorem cut_bound (f : ℕ→Bool) (m : ℕ) : 4*cross f m≤m^2 := by
  have p : 4*((cross f m:ℤ)) ≤ (m:ℤ)^2 := by
    have h : (cross f m:ℤ)+(countSide f m:ℤ)^2=(countSide f m:ℤ)*m := by
      exact_mod_cast cut_size f m
    nlinarith only [h,sq_nonneg ((m:ℤ)-2*countSide f m)]
  exact_mod_cast p


theorem plus (m : ℕ) (f g : ℕ→ℕ) :
    agg m (fun i=>f i+g i)=agg m f+agg m g := by
  induction m with
  | zero=>simp [agg]
  | succ j ih=>rw [agg_next,ih,agg_next,agg_next]; omega

theorem times (m a : ℕ) (f : ℕ→ℕ) :
    agg m (fun i=>a*f i)=a*agg m f := by
  induction m with
  | zero=>simp [agg]
  | succ j ih=>rw [agg_next,ih,agg_next];ring

theorem fall_total (e : Chord n) (es : Net n) :
    marginal e es=agg n (fun j=>agg j (fun i=>fall e es i j)) := by
  have t : saving (e::es)=
      (agg n (fun j=>agg j (fun i=>fall e es i j)))+saving es := by
    unfold saving
    rw [←plus]
    apply Tail.eqwise
    intro j hj
    rw [←plus]
    apply Tail.eqwise
    intro i hi
    have g:=backbone es ⟨i,by omega⟩ ⟨j,hj⟩
    simp only [gdist] at g
    simp only [fall,dist]
    omega
  rw [marginal,t];omega

theorem upper (e : Chord n) (es : Net n) :
    4*marginal e es ≤ n^2*(residual e es-1) := by
  have z : marginal e es ≤ (residual e es-1)*cross (side e es) n := by
    rw [fall_total,cross,← times]
    apply agg_le
    intro j hj
    rw [←times]
    apply agg_le
    intro i hi
    have t:=pair_bound e es (hi.trans hj) hj
    split <;> simp_all
  nlinarith only [z,Nat.mul_le_mul_right (residual e es-1) (cut_bound (side e es) n)]

#print axioms pair_bound
#print axioms cut_bound
#print axioms upper
end Reentry.Exchange
