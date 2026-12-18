import States
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

namespace Audit18
def base : ℕ := 10^45
theorem bp : (base : ℤ) ≠ 0 := by decide +kernel
abbrev Family := ℕ → ℝ → Prop
inductive Rep (D : Family) : ℝ → ℤ → ℕ → Prop
 | zero : Rep D 0 0 0
 | atom {i : ℕ} {x : ℝ} (h : D i x) (a : ℤ) : Rep D (a*x) (a*(base:ℤ)^i) a.natAbs
 | add {x y z w m n} : Rep D x z m → Rep D y w n → Rep D (x+y) (z+w) (m+n)
variable {D E : Family} {x y : ℝ} {z w : ℤ} {m n : ℕ}
theorem Rep.scale (a : ℤ) (p : Rep D x z m) : Rep D (a*x) (a*z) (a.natAbs*m) := by
 induction p with
 | zero => simpa using (Rep.zero (D:=D))
 | atom h b => simpa [Int.natAbs_mul,mul_assoc] using Rep.atom h (a*b)
 | add _ _ ih jh => rw [mul_add,mul_add,mul_add]; exact ih.add jh
def join (D E : Family) : Family := fun k t =>
 ∃ i j x y, D i x ∧ E j y ∧ i+j=k ∧ x*y=t
theorem Rep.times (p : Rep D x z m) (q : Rep E y w n) : Rep (join D E) (x*y) (z*w) (m*n) := by
 induction p with
 | zero => simpa using (Rep.zero (D:=join D E))
 | add _ _ ih jh => rw [add_mul,add_mul,add_mul]; exact ih.add jh
 | @atom i u h a =>
   induction q with
   | zero => simpa using (Rep.zero (D:=join D E))
   | add _ _ ih jh => rw [mul_add,mul_add,mul_add]; exact ih.add jh
   | @atom j v k b =>
     have e : join D E (i+j) (u*v) := ⟨i,j,u,v,h,k,rfl,rfl⟩
     rw [mul_mul_mul_comm,mul_mul_mul_comm a,← pow_add,← Int.natAbs_mul,← Int.cast_mul]
     exact Rep.atom e _
def up (D : Family) : Family := fun i => D (i+1)
theorem Rep.cut (p : Rep D x z m) (t : ℝ) (ht : ∀ v, D 0 v → v=t) :
 ∃ b : ℤ, ∃ x' z' m', b.natAbs ≤ m ∧ m' ≤ m ∧ x=b*t+x' ∧ z=b+base*z' ∧ Rep (up D) x' z' m' := by
 induction p with
 | zero => exact ⟨0,0,0,0,le_rfl,le_rfl,by simp,by simp,.zero⟩
 | @atom i u h a =>
   cases i with
   | zero => exact ⟨a,0,0,0,le_rfl,Nat.zero_le _,by simp [ht _ h],by simp,.zero⟩
   | succ i =>
     have g : up D i u := h
     exact ⟨0,_,_,_,Nat.zero_le _,le_rfl,by simp,by rw [pow_succ]; ring, .atom g a⟩
 | add _ _ ih jh =>
   obtain ⟨a,r,s,k,ha,hk,hx,hz,p⟩ := ih
   obtain ⟨b,u,v,l,hb,hl,hy,hw,q⟩ := jh
   exact ⟨a+b,_,_,_,(Int.natAbs_add_le _ _).trans (Nat.add_le_add ha hb),
     Nat.add_le_add hk hl,by rw [hx,hy,Int.cast_add]; ring, by rw [hz,hw];ring,p.add q⟩
theorem Rep.sound (N : ℕ) (h : ∀ i v, D i v → i<N)
 (u : ∀ i a b, D i a → D i b → a=b) (p : Rep D x z m) (hz : z=0) (hm : m<base) : x=0 := by
 induction N generalizing D x z m with
 | zero =>
   clear hz hm u
   induction p with
   | zero => rfl
   | atom k _ => exact (Nat.not_lt_zero _ (h _ _ k)).elim
   | add _ _ ih jh => rw [ih,jh,add_zero]
 | succ N ih =>
   have ex : ∃ t, ∀ v, D 0 v → v=t := by
     by_cases e : ∃ v, D 0 v
     · obtain ⟨v,hv⟩ := e; exact ⟨v,fun b hb => u 0 b v hb hv⟩
     · exact ⟨0,fun v hv => (e ⟨v,hv⟩).elim⟩
   obtain ⟨t,ht⟩ := ex
   obtain ⟨b,r,s,k,hb,hk,hx,hs,q⟩ := p.cut t ht
   have bz : b=0 := by
     apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=(base:ℤ))
     · exact ⟨-s,by rw [mul_neg]; omega⟩
     · exact lt_of_le_of_lt hb hm
   rw [bz,zero_add,hz] at hs
   have sz := (mul_eq_zero.mp hs.symm).resolve_left bp
   have er := ih (D:=up D) (fun i v hv => Nat.lt_of_succ_lt_succ (h _ _ hv))
     (fun i a b => u (i+1) a b) q sz (lt_of_le_of_lt hk hm)
   simp [hx,bz,er]
end Audit18
end
end LimitPath
