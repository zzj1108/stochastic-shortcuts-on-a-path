import RoutePoint
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace PathLaw
open Shortcuts
def cutAway (h l m x y : Nat) :=
  away (4*h+4) l x ∧ away (4*h+4) (l+m) x ∧ away (4*h+4) (l+2*m) x ∧
  away (4*h+4) l y ∧ away (4*h+4) (l+m) y ∧ away (4*h+4) (l+2*m) y ∧
  away (4*h+4) (x+m) y

def cross (a b c d x y l m : Nat) :=
  increment (extraTip a b x y) (extraTip c d x y)
    (blockTip l (micro a c (delta b d)) x y)
    (blockTip (l+2*m) (micro b d (delta a c)) x y)
def ideal (a b c d x y l m : Nat) :=
  region l m (delta (b-a) (d-c)) (delta (b+a) (d+c))
    (micro a c (delta b d)) (micro b d (delta a c)) x y


private theorem cold (a b l m x y h : Nat)
    (ha : close h l a) (hb : close h (l+2*m) b) (hm : 10*h+10≤m)
    (H : y+(4*h+4)<l+m ∨ l+m+(4*h+4)<x ∨ y+(4*h+4)<x+m) :
    extraTip a b x y=0 := by
  unfold close at ha hb
  unfold extraTip tent;omega

private theorem hot (a b l m x y h : Nat)
    (ha : close h l a) (hb : close h (l+2*m) b) (hm : 10*h+10≤m)
    (A : l+m+(4*h+4)<y) (B : x+(4*h+4)<l+m) (D : x+m+(4*h+4)<y) :
    2*h≤extraTip a b x y ∧ extraTip a b x y+1+2*((x-a)+(b-y))=b-a := by
  unfold close at ha hb
  unfold extraTip tent;omega

theorem coldBoth {a b c d x y l m h : Nat}
    (ha : close h l a) (hb : close h (l+2*m) b)
    (hc : close h l c) (hd : close h (l+2*m) d)
    (hm : 10*h+10≤m)
    (H : y+(4*h+4)<l+m ∨ l+m+(4*h+4)<x ∨ y+(4*h+4)<x+m) :
    extraTip a b x y=0 ∧ extraTip c d x y=0 :=
  ⟨cold _ _ _ _ _ _ _ ha hb hm H,cold _ _ _ _ _ _ _ hc hd hm H⟩

private theorem deq {s t a b : Nat} (e : s+a=t+b ∨ s+b=t+a) : delta s t=delta a b := by
  unfold delta;omega

theorem activeBoth {a b c d x y l m h : Nat}
    (ha : close h l a) (hb : close h (l+2*m) b)
    (hc : close h l c) (hd : close h (l+2*m) d)
    (hm : 10*h+10≤m) (A : l+m+(4*h+4)<y) (B : x+(4*h+4)<l+m) (D : x+m+(4*h+4)<y)
    (P : x+(4*h+4)<l ∨ l+(4*h+4)<x)
    (Q : y+(4*h+4)<l+2*m ∨ l+2*m+(4*h+4)<y)
    (u v : Nat) (hu : u≤2*h) (hv : v≤2*h) :
    increment (extraTip a b x y) (extraTip c d x y) u v =
      (if (x<l ↔ y<l+2*m) then delta (b+a) (d+c) else delta (b-a) (d-c)) := by
  have ⟨s,t⟩ := hot _ _ _ _ _ _ _ ha hb hm A B D
  have ⟨_,w⟩ := hot _ _ _ _ _ _ _ hc hd hm A B D
  rw [inc_active _ _ _ _ (Nat.le_trans hu s) (Nat.le_trans hv s)]
  unfold close at ha hb hc hd

  rcases P with P|P <;> rcases Q with Q|Q
  · rw [if_pos (by omega : x<l ↔ y<l+2*m)]
    apply deq;left;omega
  · rw [if_neg (by omega : ¬(x<l ↔ y<l+2*m))]
    apply deq;right;omega
  · rw [if_neg (by omega : ¬(x<l ↔ y<l+2*m))]
    apply deq;left;omega
  · rw [if_pos (by omega : x<l ↔ y<l+2*m)]
    apply deq;right;omega
end PathLaw
