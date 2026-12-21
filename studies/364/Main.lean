import Std
namespace Study364

theorem fixed (v a b : Bool) :
   (v ^^ (a ^^ b) ^^ (b ^^ a)) = v := by
  cases v <;> cases a <;> cases b <;> decide

theorem correction (ad da ada : Bool) :
   ((ad ^^ da) ^^ (ad ^^ ada) ^^ (ada ^^ da)) = false := by
  cases ad <;> cases da <;> cases ada <;> decide

theorem lift {V : Type} (op : V → V → V) (T : V → V) (z v d : V)
    (lin : ∀ x y, T (op x y)=op (T x) (T y))
    (unit : ∀ x, op x z=x) (hv : T v=v) (hd : T d=z) :
    T (op v d)=v := by rw [lin,hv,hd,unit]

theorem triple (x y z i j k : Bool) :
   ((x ^^ i ^^ j) ^^ (y ^^ j ^^ k) ^^ (z ^^ k ^^ i)) = (x ^^ y ^^ z) := by
  cases x <;> cases y <;> cases z <;> cases i <;> cases j <;> cases k <;> decide

theorem count (r t : Nat) (cover : r+58+58=3250+2)
    (weight : t=r*55) : r=3136 ∧ t=172480 ∧ t>2300 := by omega

-- audit
#print axioms fixed
#print axioms correction
#print axioms lift
#print axioms triple
#print axioms count
end Study364
