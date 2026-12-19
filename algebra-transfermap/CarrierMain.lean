import DerangementMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
open scoped Classical
variable {L : Finset (Large G)} {i j k u v w : V}
variable (h : Moore G 57) (s : Family97 C x L) (t : L.card = 57)
variable (b : B ∈ L) (g : Arm107 C x B A)
variable {H J K M : Large G} {p q r a c : V}
structure Dir111 (C : Large G) (x : V) (L : Finset (Large G)) (B A : Large G) (p y : V) : Prop where
  base : B ∈ L
  arm : Arm107 C x B A
  atP : p ∈ block97 x B
  atY : y ∈ block97 x B
  code : link110 C x L B A y p

variable (d : Dir111 C x L B A p y) (e : Dir111 C x L E F p j)
include h s d in
theorem Dir111.diff : y ≠ p := by
  obtain ⟨D,m,n,l,z,u,v,i,k⟩ := d.code
  exact fun a => (base107 h s d.base d.arm m n u v i k).2 (a ▸ (mem_inter.mp l).2)
include h s t d in
theorem Dir111.read (m : D ∈ L) (n : B ≠ D) (l : y ∈ D.pts)
    (u : z ∈ fib102 C x D) (v : z ∈ A.pts) : p ∈ G.N z := by
  obtain ⟨i,⟨r,k⟩,_⟩ := parent104 h u s.mem
  have eq := (law110 h s t d.base d.arm d.atY d.atY d.code
    (show link110 C x L B A y i from ⟨D,m,n,mem_inter.mpr ⟨(mem_inter.mp d.atY).1,l⟩,z,u,v,r,k⟩)).mp rfl
  exact eq.symm ▸ k

include h s t d e in
theorem join111 (ne : B ≠ E) :
    ∃ D ∈ L, B ≠ D ∧ E ≠ D ∧ y ∈ D.pts ∧ j ∈ D.pts ∧ p ∉ D.pts ∧
      ∃ z ∈ fib102 C x D, z ∈ A.pts ∧ z ∈ F.pts ∧ p ∈ G.N z := by
  have yp := (mem_inter.mp d.atY).1
  have jp := (mem_inter.mp e.atY).1
  have yo : y ∉ E.pts := fun m => d.diff h s
    (same109 h s d.base e.base ne d.atY (mem_inter.mpr ⟨yp,m⟩) d.atP e.atP)
  have jo : j ∉ B.pts := fun m => e.diff h s
    (same109 h s d.base e.base ne (mem_inter.mpr ⟨jp,m⟩) e.atY d.atP e.atP)
  have yj : y ≠ j := fun a => yo (a.symm ▸ (mem_inter.mp e.atY).2)
  obtain ⟨D,⟨m,l,k⟩,_⟩ := plane101 h s t yp jp yj
  have n : B ≠ D := fun a => jo (a.symm ▸ k)
  have r : E ≠ D := fun a => yo (a.symm ▸ l)
  obtain ⟨z,⟨u,v⟩,_⟩ := pick107 h s d.base d.arm m n
  obtain ⟨w,⟨u',v'⟩,_⟩ := pick107 h s e.base e.arm m r
  have i := d.read h s t m n l u v
  have i' := e.read h s t m r k u' v'
  have po := D.ind.away (parts102 u).1 i
  have zw := (flag104 h s m (mem_inter.mp d.atP).1 po).unique ⟨u,G.sym i⟩ ⟨u',G.sym i'⟩
  exact ⟨D,m,n,r,l,k,po,z,u,v,zw.symm ▸ v',i⟩
#print axioms Dir111.read
#print axioms join111

end Shortcuts.Horizon.Trade
