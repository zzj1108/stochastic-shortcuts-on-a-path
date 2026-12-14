import RoutePoint
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace PathLaw
open Shortcuts

def box (n : Nat) (f : Nat → Nat → Nat) := prefixSum n (fun x => prefixSum n (f x))
theorem chunk (n a b : Nat) (h : a+b≤n) (f : Nat → Nat)
    (u v w : Nat) (f₁ : ∀ i, i<a → f i=u)
    (f₂ : ∀ i, a≤i → i<a+b → f i=v)
    (f₃ : ∀ i, a+b≤i → i<n → f i=w) :
    prefixSum n f=a*u+b*v+(n-(a+b))*w := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  have x : prefixSum a f=a*u :=
    (prefix_ext (g:=fun _ => u) f₁).trans (prefix_const _ _)
  have y : prefixSum b (fun i => f (a+i))=b*v :=
    (prefix_ext (g:=fun _ => v) (fun i hi => f₂ _ (by omega) (by omega))).trans (prefix_const _ _)
  have z : prefixSum k (fun i => f (a+b+i))=k*w :=
    (prefix_ext (g:=fun _ => w) (fun i hi => f₃ _ (by omega) (by omega))).trans (prefix_const _ _)
  rw [hk,prefix_split,prefix_split,x,y,z,show a+b+k-(a+b)=k by omega]

theorem four_chunks (l m r : Nat) (f : Nat → Nat)
    (u v w t : Nat) (f₁ : ∀ i, i<l → f i=u)
    (f₂ : ∀ i, l≤i → i<l+m → f i=v)
    (f₃ : ∀ i, l+m≤i → i<l+2*m → f i=w)
    (f₄ : ∀ i, l+2*m≤i → i<l+2*m+r → f i=t) :
    prefixSum (l+2*m+r) f=l*u+m*v+m*w+r*t := by
  have a := chunk (l+2*m) l m (by omega) f u v w f₁ f₂ f₃
  have b : prefixSum r (fun i => f (l+2*m+i))=r*t :=
    (prefix_ext (g:=fun _ => t) (fun i hi => f₄ _ (by omega) (by omega))).trans (prefix_const _ _)
  rw [prefix_split,a,b,show l+2*m-(l+m)=m by omega]

theorem stair (m : Nat) : 2*prefixSum m (fun i => m-i)=m*(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prefix_head]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.mul_add,ih]
    simp only [Nat.add_mul,Nat.mul_one,Nat.one_mul];omega

theorem area (l m r A B C E : Nat) :
    2*box (l+2*m+r) (region l m A B C E) =
      (2*l*r+m*(m+1))*A + 2*(l+r)*m*B + 4*l*m*C + 4*m*r*E := by
  let f := fun x => prefixSum (l+2*m+r) (region l m A B C E x)
  have u (x : Nat) (hx : x<l) : f x=l*0+m*(2*C)+m*B+r*A := by
    apply four_chunks <;> intros <;> unfold region <;> (repeat' split) <;> omega
  have v (x : Nat) (hx : l≤x) (hm : x<l+m) : f x=(l+m-x)*A+r*B := by
    have eq := chunk (l+2*m+r) (x+m) (l+m-x) (by omega) (region l m A B C E x)
      0 A B (by intros;unfold region;(repeat' split) <;> omega)
        (by intros;unfold region;(repeat' split) <;> omega)
        (by intros;unfold region;(repeat' split) <;> omega)
    rw [Nat.mul_zero,Nat.zero_add,show l+2*m+r-(x+m+(l+m-x))=r by omega] at eq
    exact eq
  have w (x : Nat) (hx : l+m≤x) (hm : x<l+2*m) : f x=r*(2*E) := by
    have eq := chunk (l+2*m+r) (l+2*m) 0 (by omega) (region l m A B C E x)
      0 0 (2*E) (by intros;unfold region;(repeat' split) <;> omega)
        (by intros;omega)
        (by intros;unfold region;(repeat' split) <;> omega)
    rw [Nat.mul_zero,Nat.mul_zero,Nat.zero_add,
      show l+2*m+r-(l+2*m+0)=r by omega] at eq
    exact eq
  have z (x : Nat) (hx : l+2*m≤x) : f x=0 := by
    unfold f
    rw [prefix_ext (g:=fun _=>0) (by intro i hi; change region l m A B C E x i=0;unfold region;(repeat' split) <;> omega),prefix_const,Nat.mul_zero]
  have pf : prefixSum l f=l*(l*0+m*(2*C)+m*B+r*A) :=
    (prefix_ext (g:=fun _ => l*0+m*(2*C)+m*B+r*A) u).trans (prefix_const _ _)
  have ps : prefixSum m (fun i => f (l+i)) = A*prefixSum m (fun i => m-i)+m*(r*B) := by
    rw [prefix_ext (g:=fun i => A*(m-i)+r*B) (by
      intro i hi; rw [v _ (by omega) (by omega),show l+m-(l+i)=m-i by omega,Nat.mul_comm (m-i)]),
      prefix_plus,prefix_scale,prefix_const]
  have pt : prefixSum m (fun i => f (l+m+i))=m*(r*(2*E)) :=
    (prefix_ext (g:=fun _ => r*(2*E)) (fun i hi=>w _ (by omega) (by omega))).trans (prefix_const _ _)
  have pq : prefixSum r (fun i => f (l+2*m+i))=0 := by
    rw [prefix_ext (g:=fun _ => 0) (fun i _=>z _ (by omega)),prefix_const,Nat.mul_zero]
  change 2*prefixSum (l+2*m+r) f=_
  rw [prefix_split,pq,Nat.add_zero,show l+2*m=l+m+m by omega,prefix_split,pt,prefix_split,pf,ps]
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add 2 (A*_),show 2*(A*prefixSum m (fun i=>m-i)) =
    A*(2*prefixSum m (fun i=>m-i)) by ac_rfl,stair]
  natPoly

#print axioms area
end PathLaw
