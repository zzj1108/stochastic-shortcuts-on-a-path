import Near
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Paths Study561 Coclique
namespace Near
variable {V : Type} [DecidableEq V] {G : Graph V} {f : V → Int}

def CanAdd (G : Graph V) (f : V → Int) (x : V) :=
  f x=0 ∧ ∀ y, f y=1 → G.a x y=0

theorem add399 (h : Free G f) (s : S G.vs f=399) :
    ∃ x, CanAdd G f x ∧ ∀ z, CanAdd G f z → z=x := by
  obtain ⟨x,⟨fx,ax⟩,u⟩ := extension399 h s
  refine ⟨x,⟨fx,?_⟩,?_⟩
  · intro y fy
    have n := term G f (fun i => by have := h.bit i;omega) x y
    rw [fy,Int.mul_one,ax] at n
    have := G.bit x y; omega
  · intro z hz
    have zz (y : V) : G.a z y * f y=0 := by
      rcases h.bit y with e|e
      · rw [e,Int.mul_zero]
      · rw [hz.2 y e,Int.zero_mul]
    exact u z hz.1 (by simp only [A,zz,fixed,Int.mul_zero])

def cut (f : V → Int) (x y : V) := if x=y then 0 else f y
def CanDelete (G : Graph V) (f : V → Int) (x : V) :=
  f x=1 ∧ Free G (cut f x)

theorem loss (G : Graph V) (f : V → Int) (x : V) :
    S G.vs f-S G.vs (cut f x)=f x := by
  have eq (y : V) : f y-cut f x y=if x=y then f y else 0 := by
    unfold cut;split <;> omega
  rw [←sub]
  simp only [eq,point G.vs x f G.nodup,if_pos (G.all x)]

theorem lossA (G : Graph V) (f : V → Int) (x y : V) :
    A G f y-A G (cut f x) y=G.a y x*f x := by
  have eq (z : V) : G.a y z*f z-G.a y z*cut f x z=
      if x=z then G.a y z*f z else 0 := by
    unfold cut;split <;> simp
  unfold A
  rw [←sub]
  simp only [eq,point G.vs x (fun z => G.a y z*f z) G.nodup,if_pos (G.all x)]

theorem lossDot (G : Graph V) (f v : V → Int) (x : V) :
    dot G f v-dot G (cut f x) v=f x*v x := by
  have eq (y : V) : f y*v y-cut f x y*v y=if x=y then f y*v y else 0 := by
    unfold cut;split <;> simp
  unfold dot
  rw [←sub]
  simp only [eq,point G.vs x (fun y => f y*v y) G.nodup,if_pos (G.all x)]

theorem reverse401 (s : S G.vs f=401) (x : V) (h : CanDelete G f x) :
    dot G f (A G f)=16 := by
  have b := loss G f x
  have fx := h.1
  have sz : S G.vs (cut f x)=400 := by omega
  have t := equitable h.2 sz x
  have cx : cut f x x=0 := by simp [cut]
  have a := lossA G f x x
  rw [G.loop,Int.zero_mul] at a
  have q := lossDot G f (A G f) x
  have r := lossDot G f (A G (cut f x)) x
  rw [pairing G (cut f x) f,fx,Int.one_mul] at q
  rw [fx,Int.one_mul] at r
  have zero (y : V) : cut f x y * A G (cut f x) y=0 := by
    rcases h.2.bit y with e|e
    · rw [e,Int.zero_mul]
    · rw [vanishes h.2 y e,Int.mul_zero]
  have z : dot G (cut f x) (A G (cut f x))=0 := by
    simp only [dot,zero,fixed,Int.mul_zero]
  omega

theorem deletion401 (G : Graph V) (f : V → Int) (p : ∀ x, f x=0 ∨ f x=1)
    (s : S G.vs f=401) :
    16 ≤ dot G f (A G f) ∧ (dot G f (A G f)=16 ↔ ∃ x, CanDelete G f x) ∧
    (∀ x z, CanDelete G f x → CanDelete G f z → x=z) := by
  obtain ⟨low,eq⟩ := lower401 G f p s
  refine ⟨low,⟨?_,?_⟩,?_⟩
  · intro e
    obtain ⟨x,fx,_,star⟩ := eq e
    refine ⟨x,fx,⟨?_,?_⟩⟩
    · intro y
      unfold cut
      split
      · exact Or.inl rfl
      · exact p y
    · intro y z fy fz
      unfold cut at fy fz
      split at fy
      · omega
      · next ny =>
        split at fz
        · omega
        · next nz =>
          rcases G.bit y z with a|a
          · exact a
          · rcases star y z fy fz a with h|h
            · exact False.elim (ny h.symm)
            · exact False.elim (nz h.symm)
  · rintro ⟨x,h⟩
    exact reverse401 s x h
  · intro x z hx hz
    obtain ⟨y,fy,ay,_⟩ := eq (reverse401 s x hx)
    have unique (w : V) (hw : CanDelete G f w) : w=y := by
      apply Classical.byContradiction
      intro ne
      have cy : cut f w y=1 := by simp [cut,ne,fy]
      have no := vanishes hw.2 y cy
      have v := lossA G f w y
      rw [hw.1,Int.mul_one] at v
      have := G.bit y w
      omega
    exact (unique x hx).trans (unique z hz).symm

#print axioms add399
#print axioms reverse401
#print axioms deletion401
end Near
