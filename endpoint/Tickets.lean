import LimitSet
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}

open EndPell Finset
open scoped Classical
def Row.M (j : Row) (h : ℕ) : ℤ := match j with
  | .A | .C => 8*h+1 | .B | .D => 8*h-1

def Row.adjust (j : Row) (p : Point) : Point :=
  if j.lag=2 then EndPell.flip p else p

structure Ticket where
  h : ℕ
  r : Row
  p : Point
deriving DecidableEq

namespace Ticket
variable {b : Ticket} {J : ℕ}
structure OK (b : Ticket) (J : ℕ) : Prop where
  hp : 0<b.h
  cap : b.h≤J
  red : seed b.p
  norm : Pell.norm b.p.1 b.p.2=b.r.M b.h

def coord (b : Ticket) (k : ℕ) := b.r.adjust (Pell.orbit b.p k)
def sz (b : Ticket) (k : ℕ) :=
  ((b.coord k).1+(b.coord k).2+b.r.lag).toNat

theorem coordPos (a : b.OK J) (k : ℕ) : 0<(b.coord k).1 ∧ 0≤(b.coord k).2 := by
  obtain ⟨q,w,_⟩ := orbit_good a.red k
  unfold coord Row.adjust; split <;> first | omega | (simp only [EndPell.flip];omega)
theorem sz_eq (a : b.OK J) (k : ℕ) :
    (b.sz k:ℤ)=(b.coord k).1+(b.coord k).2+b.r.lag := by
  have := coordPos a k
  have u : 0≤b.r.lag := by cases b.r <;> decide
  exact Int.toNat_of_nonneg (by omega)

theorem hit (a : b.OK J) (k : ℕ) :
    Hit (b.sz k) b.h b.r (b.coord k).1 (b.coord k).2 := by
  obtain ⟨u,v⟩ := coordPos a k
  refine ⟨a.hp,u,v,sz_eq a k,?_⟩
  have m := (Pell.orbit_norm b.p k).trans a.norm
  have co := EndPell.flip_norm (Pell.orbit b.p k).1 (Pell.orbit b.p k).2
  unfold coord Row.adjust
  cases x : b.r <;> rw [x] at m <;> norm_num [Row.N,Row.lag,Row.M] at m ⊢ <;>
    first | exact m | (unfold EndPell.flip at co ⊢;dsimp only at co ⊢;omega)

theorem step (b : Ticket) (i : ℕ) : b.coord (i+1)=Pell.step (b.coord i) := by
  unfold coord Row.adjust
  rw [Pell.orbit];split
  · apply Prod.ext <;> simp only [Pell.step,EndPell.flip] <;> omega
  · rfl

theorem growth (a : b.OK J) (k : ℕ) :
    0<b.sz k ∧ b.sz k<b.sz (k+1) ∧ b.sz (k+1)≤8*b.sz k := by
  have h := sz_eq a k
  have t := sz_eq a (k+1)
  have g := coordPos a k
  have u : 0≤b.r.lag := by cases b.r <;> decide
  rw [step] at t;unfold Pell.step at t;omega

theorem sz_mono (a : b.OK J) : StrictMono b.sz := strictMono_nat_of_lt_succ fun k => (growth a k).2.1

theorem cap (a : b.OK J) : b.p.1^2≤81*(J:ℤ) ∧ b.p.2^2≤81*(J:ℤ) := by
  have u := finite_seed_bound a.red
  have v := a.norm
  have h := a.hp;have l := a.cap
  have c : b.r.M b.h≤9*(J:ℤ) := by cases b.r <;> simp only [Row.M] <;> omega
  simp only [sq];omega

theorem initial (a : b.OK J) : b.sz 0≤1000*J := by
  have e := cap a
  have s : b.p.1≤81*(J:ℤ) ∧ b.p.2≤81*(J:ℤ) := by
    have aux (x : ℤ) : x≤x^2 := by rcases le_or_gt x 0 with g|g;exact g.trans (sq_nonneg _);nlinarith [show 1≤x by omega]
    exact ⟨(aux _).trans e.1,(aux _).trans e.2⟩
  have h := sz_eq a 0
  have l : b.r.lag≤2 := by cases b.r <;> decide
  have p := a.hp;have t := a.cap
  unfold coord Row.adjust at h
  split at h <;> simp only [Pell.orbit,EndPell.flip] at h <;> omega

theorem inject {d : Ticket} (b' : b.OK J) (d' : d.OK J) (k l : ℕ)
    (s : bound*J≤b.sz k) (eq : b.sz k=d.sz l) : b=d ∧ k=l := by
  have x := hit b' k
  have y := hit d' l;rw [←eq] at y
  have c := close_back x ((Nat.mul_le_mul_left bound b'.cap).trans s)
  have g := c.only (close_back y ((Nat.mul_le_mul_left bound d'.cap).trans s))
  rw [←g] at y
  obtain ⟨r,u,v⟩ := x.unique y c.small
  unfold coord Row.adjust at u v
  rw [r] at u v
  have p : Pell.orbit b.p k=Pell.orbit d.p l := by
    apply Prod.ext <;> split_ifs at u v <;> first | omega | (simp only [EndPell.flip] at u v;omega)
  obtain ⟨q,w⟩ := EndPell.unique b'.red d'.red k l p
  exact ⟨by cases b; cases d;simpa only [Ticket.mk.injEq] using And.intro g (And.intro r q),w⟩

theorem capture (a : Hit n h j z w) (s : 100000*h≤n) (jh : h≤J) :
    ∃ b : Ticket, b.OK J ∧ b.h=h ∧ b.r=j ∧ ∃ k, b.sz k=n := by
  have l := a.size;have no := a.norm
  have p := a.pos
  have m : 0<j.M h := by cases j <;> simp only [Row.M];all_goals omega
  have t : w≤z ∧ z<2*w := by
    have nn : (100000:ℝ)≤n := by exact_mod_cast (show 100000≤n by omega)
    have bd : (j.lag:ℝ)≤2 := by cases j <;> norm_num [Row.lag]
    have e : (n:ℝ)=z+w+(j.lag:ℝ) := by exact_mod_cast l
    have o := abs_le.mp (a.offset s)
    have cn : 0≤(n:ℝ)-j.lag := by linarith
    exact_mod_cast (show (w:ℝ)≤z ∧ (z:ℝ)<2*w by
      constructor <;> linarith only [e,nn,bd,o,mul_le_mul_of_nonneg_right accurate.1.le cn,
        mul_le_mul_of_nonneg_right accurate.2.le cn])
  have q : ∃ v : Point, good v ∧ Pell.norm v.1 v.2=j.M h ∧ j.adjust v=(z,w) := by
    by_cases y : j.lag=2
    · have eq : Pell.norm (2*w-z) (z-w)=j.M h := by
        have i : Pell.norm (2*w-z) (z-w)= -Pell.norm z w := by unfold Pell.norm;ring
        rw [i,no];cases j <;> norm_num [Row.lag,Row.N,Row.M] at y ⊢; omega
      exact ⟨(2*w-z,z-w),⟨by dsimp;omega,by dsimp;omega,eq.symm ▸ m⟩,eq,by
        rw [Row.adjust,if_pos y];simp only [EndPell.flip,Prod.mk.injEq];omega⟩
    · have eq : Pell.norm z w=j.M h := by
        rw [no];cases j <;> norm_num [Row.lag,Row.N,Row.M] at y ⊢
      exact ⟨(z,w),⟨a.zpos,a.wpos,eq.symm ▸ m⟩,eq,by rw [Row.adjust,if_neg y]⟩
  obtain ⟨v,g,qv,aj⟩ := q
  obtain ⟨u,k,se,or'⟩ := EndPell.reduce v g
  have r := Pell.orbit_norm u k; rw [or'] at r
  refine ⟨⟨h,j,u⟩,⟨p,jh,se,r.symm.trans qv⟩,rfl,rfl,k,?_⟩
  simp only [sz,coord,or',aj];omega
#print axioms capture
#print axioms inject
end Ticket
end Ends
