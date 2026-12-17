import Greedy23
import Fee24
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}

def Cap24 (r : ℝ) : Set Trio := box 3 ∩ {u | ¬Four23 u r}
def BestCap24 (u : Trio) (p r : ℝ) := u∈Cap24 r ∧ ∀ v∈Cap24 r, energy u p≤energy v p

theorem slabs24 (m : a≤b) (n : b≤c)
    (s0 : ∀ z, End23 u z → Slab23 a z r ∨ Slab23 b z r ∨ Slab23 c z r) :
    ¬Four23 u r := by
  rintro ⟨x,y,z,d,hx,hy,hz,hd,g,j0,k0⟩
  unfold Slab23 at s0
  have f : a≤x:=by rcases s0 x hx with w|w|w <;> linarith
  have g0 : b≤y:=by rcases s0 y hy with w|w|w <;> linarith
  have h0 : c≤z:=by rcases s0 z hz with w|w|w <;> linarith
  rcases s0 d hd with w|w|w <;> linarith

theorem three_zero24 (g : u∈box 3) : Three23 u ↔ ¬Four23 u 0 := by
  constructor
  · rintro ⟨a,b,c,_,m,n,_,f⟩
    apply slabs24 m n
    intro y0 k0
    have l : Site23 a b c y0:=by
      rcases k0 with ⟨i,t|t⟩
      · rw [t]; exact (f i).1
      · rw [t]; exact (f i).2
    rcases l with rfl|rfl|rfl <;> simp [Slab23]
  · intro t
    obtain ⟨v,_,m,w⟩:=compress23 g le_rfl t
    exact (dist_le_zero.mp w) ▸ m

theorem selector24 (h0 : End23 u x) :
    ∃ f : Trio→ℝ, Continuous f ∧ f u=x ∧ ∀ v, End23 v (f v) := by
  obtain ⟨i,h1|h1⟩:=h0
  · exact ⟨fun v=>(v i).1,(continuous_apply i).fst,h1.symm,fun v=>⟨i,Or.inl rfl⟩⟩
  · exact ⟨fun v=>(v i).2,(continuous_apply i).snd,h1.symm,fun v=>⟨i,Or.inr rfl⟩⟩

theorem cap_compact24 (r : ℝ) : IsCompact (Cap24 r) := by
  have h0 : IsOpen {u : Trio | Four23 u r} := by
    rw [isOpen_iff_forall_mem_open]
    rintro w ⟨a,b,c,d,ha,hb,hc,hd,l,m,n⟩
    obtain ⟨f,cf,rfl,hf⟩:=selector24 ha
    obtain ⟨g,cg,rfl,hg⟩:=selector24 hb
    obtain ⟨j,cj,rfl,hj⟩:=selector24 hc
    obtain ⟨k,ck,rfl,hk⟩:=selector24 hd
    refine ⟨{v | f v+r<g v} ∩ {v | g v+r<j v} ∩ {v | j v+r<k v},?_,
      ((isOpen_lt (cf.add continuous_const) cg).inter (isOpen_lt (cg.add continuous_const) cj)).inter
        (isOpen_lt (cj.add continuous_const) ck),⟨⟨l,m⟩,n⟩⟩
    rintro v ⟨⟨x0,y0⟩,z0⟩
    exact ⟨_,_,_,_,hf v,hg v,hj v,hk v,x0,y0,z0⟩
  exact (compact_box 3).inter_right h0.isClosed_compl

theorem flat24 (z : 0≤r) : (fun _ : Fin 3=>anchor)∈Cap24 r := by
  let w : Trio:=fun _=>anchor
  refine ⟨mem_of_valid (fun _=>anchor_valid),slabs24 (u:=w) anchor_valid.2.1 le_rfl ?_⟩
  rintro t0 ⟨i,hi|hi⟩
  · exact Or.inl ⟨hi.ge,by rw [hi]; exact le_add_of_nonneg_right z⟩
  · exact Or.inr (Or.inl ⟨hi.ge,by rw [hi]; exact le_add_of_nonneg_right z⟩)

theorem cap_exists24 (p : ℝ) (z : 0≤r) : ∃ u, BestCap24 u p r := by
  obtain ⟨u,h0,h1⟩:=(cap_compact24 r).exists_isMinOn ⟨_,flat24 z⟩
    (cont_energy continuous_id (continuous_const (y:=p))).continuousOn
  exact ⟨u,h0,fun v g=>h1 g⟩

theorem near_pair24 (g : ¬Four23 u r) (sep : ∀ i j, (u i).1+r<(u j).2) : Pair24 u r := by
  have L (i : Fin 3) : End23 u (u i).1:=⟨i,Or.inl rfl⟩
  have R0 (i : Fin 3) : End23 u (u i).2:=⟨i,Or.inr rfl⟩
  have both : (∀ i j, (u i).1+r≥(u j).1) ∨ (∀ i j, (u i).2+r≥(u j).2) := by
    by_contra! k0
    obtain ⟨⟨i,j,a0⟩,k,l,b0⟩:=k0
    exact g ⟨_,_,_,_,L i,L j,R0 k,R0 l,a0,sep j k,b0⟩
  by_contra h0
  unfold Pair24 at h0
  push_neg at h0
  rcases both with m|m
  · have q0 (i j : Fin 3) (ne : i≠j) : r < |(u i).2-(u j).2| :=
      h0 i j ne (abs_le.mpr ⟨by linarith [m i j],by linarith [m j i]⟩)
    obtain ⟨i,j,k,o,x0,y0,_⟩:=sort_error 0 (fun i=>(u i).2)
    have x1:=q0 i j o.1
    have y1:=q0 j k o.2.2
    rw [abs_of_nonpos (sub_nonpos.mpr x0)] at x1
    rw [abs_of_nonpos (sub_nonpos.mpr y0)] at y1
    exact g ⟨_,_,_,_,L i,R0 i,R0 j,R0 k,sep i i,by linarith,by linarith⟩
  · have q0 (i j : Fin 3) (ne : i≠j) : r < |(u i).1-(u j).1| := by
      by_contra! b0
      exact not_lt.mpr (abs_le.mpr ⟨by linarith [m i j],by linarith [m j i]⟩) (h0 i j ne b0)
    obtain ⟨i,j,k,o,x0,y0,_⟩:=sort_error 0 (fun i=>(u i).1)
    have x1:=q0 i j o.1
    have y1:=q0 j k o.2.2
    rw [abs_of_nonpos (sub_nonpos.mpr x0)] at x1
    rw [abs_of_nonpos (sub_nonpos.mpr y0)] at y1
    exact g ⟨_,_,_,_,L i,L j,L k,R0 k,by linarith,by linarith,sep k k⟩

#print axioms near_pair24
#print axioms cap_exists24
#print axioms three_zero24
end
end LimitPath
