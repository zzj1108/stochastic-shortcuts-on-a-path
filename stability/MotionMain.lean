import Band19
import Row019
import Row119
import Row219
import Row319
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

variable {a b c d i j k l p r : ℝ}
def canonical19 (p a b c d : ℝ) := region19 a b c d ∧ Best (braid a b c d) p
def travel19 (h a b c d : ℝ) :=
 (60/1000*h ≤ -a ∧ -a ≤ 200/1000*h) ∧
 (230/1000*h ≤ b ∧ b ≤ 470/1000*h) ∧
 (220/1000*h ≤ -c ∧ -c ≤ 490/1000*h) ∧
 (35/1000*h ≤ d ∧ d ≤ 165/1000*h)

theorem motion19 (hp : prob16 p) (hr : prob16 r) (le : p≤r)
 (u : canonical19 p a b c d) (v : canonical19 r i j k l) :
 travel19 (r-p) (i-a) (j-b) (k-c) (l-d) := by
 have A:=Row019.step u.1 v.1 hp hr le u.2 v.2
 have B:=Row119.step u.1 v.1 hp hr le u.2 v.2
 have C:=Row219.step u.1 v.1 hp hr le u.2 v.2
 have D:=Row319.step u.1 v.1 hp hr le u.2 v.2
 have M : size19 (i-a) (j-b) (k-c) (l-d) ≤ (r-p)/2 := by
   have m (x y z t : ℝ) : size19 x y z t=|x| ∨ size19 x y z t=|y| ∨
       size19 x y z t=|z| ∨ size19 x y z t=|t| := by
     unfold size19
     rcases max_choice (max |x| |y|) (max |z| |t|) with f|f
     · rw [f]; rcases max_choice |x| |y| with g|g <;> rw [g] <;> tauto
     · rw [f]; rcases max_choice |z| |t| with g|g <;> rw [g] <;> tauto
   rcases m (i-a) (j-b) (k-c) (l-d) with e|e|e|e <;>
     rw [e] at A B C D ⊢ <;> rw [abs_le]
   · rcases abs_cases (i-a) with f|f <;> rw [f.1] at A <;> constructor <;> linarith only [A,le,f.2]
   · rcases abs_cases (j-b) with f|f <;> rw [f.1] at B <;> constructor <;> linarith only [B,le,f.2]
   · rcases abs_cases (k-c) with f|f <;> rw [f.1] at C <;> constructor <;> linarith only [C,le,f.2]
   · rcases abs_cases (l-d) with f|f <;> rw [f.1] at D <;> constructor <;> linarith only [D,le,f.2]
 unfold travel19
 repeat' first | constructor | linarith only [A,B,C,D,M]

theorem no_repeat19 (hp : prob16 p) (hr : prob16 r) (lt : p<r) {w : Trio}
 (v : Best w p) : ¬ Best w r := by
 intro z
 obtain ⟨a,b,c,d,g,u,m⟩:=sites19 hp v
 have h : Best (braid a b c d) r := by
   rcases m with e|e
   · exact backward19 z e
   · exact backward19 (flip_best z) e
 have f:=motion19 (a:=a) (b:=b) (c:=c) (d:=d) (i:=a) (j:=b) (k:=c) (l:=d)
   hp hr lt.le ⟨g,u⟩ ⟨g,h⟩
 linarith only [f.1.1,lt]

theorem stable_interval19 (hp : prob16 p) :
 Nat.card (All19 p) = 12 ∧
 ∃ a b c d, canonical19 p a b c d ∧ (0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<1 ∧ b-a<d-c) ∧
 (∀ w, Best w p ↔ Orbit18 (braid a b c d) w) ∧
 (∀ i j k l, canonical19 p i j k l → i=a ∧ j=b ∧ k=c ∧ l=d) ∧
 (∀ r i j k l, prob16 r → p≤r → canonical19 r i j k l →
   travel19 (r-p) (i-a) (j-b) (k-c) (l-d)) := by
 obtain ⟨a,b,c,d,g,o,v,h,_⟩:=interval19 hp
 exact ⟨twelve19 hp,a,b,c,d,⟨g,v⟩,o,h,fun _ _ _ _ t=>same19 hp g t.1 v t.2,
  fun _ _ _ _ _ k e t=>motion19 hp k e ⟨g,v⟩ t⟩
#print axioms motion19
#print axioms no_repeat19
#print axioms stable_interval19
end
end LimitPath
