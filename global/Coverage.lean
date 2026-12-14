import BoxProof
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace Packed
open Fast

def legal (n : Nat) (e f g : Edge) :=
  ok n e ∧ ok n f ∧ ok n g ∧ idx e < idx f ∧ idx f < idx g
def feasible (n : Nat) (v : P) := ∃ e f g, legal n e f g ∧ score n e f g=v
def covers (n : Nat) (L : List P) :=
  ∀ p, feasible n p → ∃ q∈L, p.s≤q.s ∧ p.t≤q.t ∧ p.u≤q.u

namespace Fast
variable {L : List P} {p q t e f g : Edge} {i j m l r : Nat}
theorem idxEq (e : Edge) : idx e = key e*1024+(26*e.1+e.2) := rfl
theorem unique_key (a : ok 26 e) (b : ok 26 f) (eq : idx e=idx f) : e=f := by
  rw [idxEq,idxEq] at eq;unfold ok at a b;have same : key e=key f := by omega
  apply Prod.ext <;> omega

theorem nextKey (a : ok 26 e) (b : ok 26 f) (lt : idx e<idx f) : key e≤key f := by
  rw [idxEq,idxEq] at lt;unfold ok at a b;omega

def half (e : Edge) : Edge := (e.1,2*(e.2/2))
theorem ranges (a : ok 26 e) :
    fits 1 1 (base (key e)) e ∧ fits 0 1 (half e) e ∧ fits 0 0 e e ∧
    half e ∈ horizontal (base (key e)) ∧ e ∈ vertical (half e) ∧
    ∀ j, j ≤ key e → key e ∈ choices j := by
  rcases e with ⟨u,v⟩
  simp only [ok] at a
  have keyEq : key (u,v) = 13*(u/2)+v/2 := rfl
  have t : base (key (u,v)) = (2*(u/2),2*(v/2)) := by
    have bj (j : Nat) : base j=(2*(j/13),2*(j%13)) := rfl
    rw [keyEq,bj];congr 1 <;> omega
  rw [t,keyEq]
  have add1 (u : Nat) : Nat.add u 1=u+1 := rfl
  simp [fits,inside,tip,half,horizontal,vertical,choices,add1]
  repeat' apply And.intro
  all_goals intros
  all_goals omega

def boundedBy (L : List P) (e f g : Edge) :=
    ∃ v∈L, (score 26 e f g).s≤v.s ∧ (score 26 e f g).t≤v.t ∧ (score 26 e f g).u≤v.u

theorem test_ok (a : fits l r p e) (b : fits l r q f) (c : fits l r t g)
    (h : test L l r p q t=true) : boundedBy L e f g := by
  obtain ⟨v,mem,d⟩ := List.any_eq_true.mp h
  simp only [dom,Bool.and_eq_true,Nat.ble_eq] at d
  obtain ⟨m,n,k⟩ := encloses a b c
  exact ⟨v,mem,m.trans d.1.2,n.trans d.1.1,k.trans d.2⟩

theorem descend {s : Edge → List Edge} {fcn : Edge → Edge → Edge → Bool}
    (h : split s fcn p q t = true) (a : e∈s p) (b : f∈s q) (c : g∈s t) :
    fcn e f g=true :=
  List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h e a) f b) g c

def complete (L : List P) := ∀ i∈choices 0, (choices i).all (band L i)=true
theorem cover (h : complete L) : covers 26 L := by
  rintro _ ⟨e,f,g,⟨u,v,w,d,k⟩,rfl⟩
  obtain ⟨u1,u2,u3,u4,u5,u6⟩ := ranges u
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := ranges v
  obtain ⟨w1,w2,w3,w4,w5,w6⟩ := ranges w
  have y := List.all_eq_true.mp (h _ (u6 0 (Nat.zero_le _))) _ (v6 _ (nextKey u v d))
  have z := List.all_eq_true.mp y _ (w6 _ (nextKey v w k))
  change broad L (base (key e)) (base (key f)) (base (key g))=true at z
  rcases Bool.or_eq_true_iff.mp z with h1|h1
  · exact test_ok u1 v1 w1 h1
  have z' := descend h1 u4 v4 w4
  rcases Bool.or_eq_true_iff.mp z' with h2|h2
  · exact test_ok u2 v2 w2 h2
  have z'' := descend h2 u5 v5 w5
  apply test_ok u3 v3 w3 (L:=L)
  have chk : (admiss e && admiss f && admiss g && Nat.blt (idx e) (idx f) && Nat.blt (idx f) (idx g))=true := by
    simp only [admiss,Bool.and_eq_true,Nat.blt_eq]
    exact ⟨⟨⟨⟨u.1,v.1⟩,w.1⟩,d⟩,k⟩
  simpa only [leaf,chk,if_true] using z''

def remaining (L : List P) (i j : Nat) := ((choices i).drop j).all (band L i)=true
theorem prepend (s : sample L i j m = true) (r : remaining L i (j+m)) : remaining L i j := by
  unfold remaining at *
  rw [←List.take_append_drop m ((choices i).drop j),List.all_append,List.drop_drop]
  exact Bool.and_eq_true_iff.mpr ⟨s,r⟩
#print axioms unique_key
#print axioms cover
end Fast
end Packed
