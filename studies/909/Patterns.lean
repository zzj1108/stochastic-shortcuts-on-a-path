import Four
set_option maxHeartbeats 8000000
namespace Four909
open Star908 Capacity909

def check2 (a b : Nat) := allowed a b ∧ allowed b a
instance (a b : Nat) : Decidable (check2 a b) := by unfold check2; infer_instance
def valid (a b c d : Nat) :=
  check2 a b ∧ check2 a c ∧ check2 a d ∧ check2 b c ∧ check2 b d ∧ check2 c d
instance (a b c d : Nat) : Decidable (valid a b c d) := by unfold valid; infer_instance

def hits (a b c d : Nat) : Prop :=
    (a=10 ∧ b=10 ∧ c=18 ∧ d=18) ∨
    (a=10 ∧ b=14 ∧ c=16 ∧ d=16) ∨
    (a=12 ∧ b=12 ∧ c=16 ∧ d=16) ∨
    (a=12 ∧ b=14 ∧ c=14 ∧ d=16) ∨
    (a=14 ∧ b=14 ∧ c=14 ∧ d=14)
instance (a b c d : Nat) : Decidable (hits a b c d) := by unfold hits; infer_instance

theorem finite : ∀ i : Fin 8, ∀ j : Fin 10, ∀ k : Fin 15,
    let a := 2*i.val
    let b := 2*j.val
    let c := 2*k.val
    let d := 56-(a+b+c)
    a≤b → b≤c → c≤d → a+b+c+d=56 → valid a b c d → hits a b c d :=
  by decide +kernel

theorem classify (a b c d : Nat) (s : a+b+c+d=56)
    (o : a≤b ∧ b≤c ∧ c≤d) (e : a%2=0 ∧ b%2=0 ∧ c%2=0)
    (test : valid a b c d) : hits a b c d := by
  have z := finite ⟨a/2,by omega⟩ ⟨b/2,by omega⟩ ⟨c/2,by omega⟩
  dsimp only at z
  rw [show 2*(a/2)=a by omega,show 2*(b/2)=b by omega,show 2*(c/2)=c by omega,
    show 56-(a+b+c)=d by omega] at z
  exact z o.1 o.2.1 o.2.2 s test

variable {G : Graph}
def linked (x y : View G) := Nonempty (Compare x y) ∧ Nonempty (Compare y x)

theorem both (x y : View G) (l : linked x y) : check2 (N x) (N y) := by
  obtain ⟨⟨h⟩,⟨k⟩⟩ := l
  exact ⟨compatible x y h,compatible y x k⟩

theorem listBound (x y z w : View G)
    (s : N x+N y+N z+N w=56)
    (o : N x≤N y ∧ N y≤N z ∧ N z≤N w)
    (xy : linked x y) (xz : linked x z) (xw : linked x w)
    (yz : linked y z) (yw : linked y w) (zw : linked z w) :
    hits (N x) (N y) (N z) (N w) ∧ 80≤F x ∧ F x≤98 := by
  have h := classify _ _ _ _ s o ⟨x.d.hEven,y.d.hEven,z.d.hEven⟩
    ⟨both x y xy,both x z xz,both x w xw,both y z yz,both y w yw,both z w zw⟩
  refine ⟨h,?_⟩
  obtain ⟨v⟩ := xy.1
  have r := v.four
  have a := signature x
  have b := signature y
  have i := degrees x
  have j := degrees y
  unfold strength at a b
  rcases h with ⟨p,q,_⟩|⟨p,q,_⟩|⟨p,q,_⟩|⟨p,q,_⟩|⟨p,q,_⟩ <;>
    rw [p] at a <;> rw [q] at b <;> omega
end Four909

#print axioms Four909.finite
#print axioms Four909.classify
#print axioms Four909.both
#print axioms Four909.listBound
