import SynthesisMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
theorem forced81 (h : Moore G 57) (d : dist S T = 57)
    (p : x ∈ add S T) (q : y ∈ add S T) (ne : x ≠ y)
    (a : z ∈ G.N x) (b : z ∈ G.N y) : z ∈ add T S := by
  refine mem_sdiff.mpr ⟨?_,T.ind.away (mem_sdiff.mp p).1 a⟩
  by_contra o
  have c := perfect h d o
  have l : (G.N z ∩ add S T).card ≤ 1 := by change hits G (add S T) z ≤ 1; omega
  exact ne (card_le_one.mp l x (mem_inter.mpr ⟨G.sym a,p⟩) y (mem_inter.mpr ⟨G.sym b,q⟩))

theorem closure81 (h : Moore G 57) (d : dist S T = 57) (e : dist U R = 57)
    (two : 2 ≤ (add S T ∩ add U R).card) :
    ∃ z ∈ add T S ∩ add R U, 2 ≤ (G.N z ∩ (add S T ∩ add U R)).card := by
  obtain ⟨x,p,y,q,ne⟩ := one_lt_card.mp two
  obtain ⟨a,b⟩ := mem_inter.mp p
  obtain ⟨c,f⟩ := mem_inter.mp q
  obtain ⟨z,u,v⟩ := h.via ne (fun l => T.ind.away (mem_sdiff.mp a).1 l (mem_sdiff.mp c).1)
  exact ⟨z,mem_inter.mpr ⟨forced81 h d a c ne u v,forced81 h e b f ne u v⟩,
    one_lt_card.mpr ⟨x,mem_inter.mpr ⟨G.sym u,p⟩,y,mem_inter.mpr ⟨G.sym v,q⟩,ne⟩⟩

theorem pencil81 (h : Moore G 57) (d : dist S T = 57) (e : dist U R = 57)
    (one : add T S ∩ add R U = {z}) (two : 2 ≤ (add S T ∩ add U R).card) :
    add S T ∩ add U R ⊆ G.N z := by
  intro x p
  obtain ⟨a,pa,b,pb,ab⟩ := one_lt_card.mp two
  have v : ∃ y ∈ add S T ∩ add U R, x ≠ y := by
    by_cases l : x=a
    · exact ⟨b,pb,l.symm ▸ ab⟩
    exact ⟨a,pa,l⟩
  obtain ⟨y,q,ne⟩ := v
  obtain ⟨i,j⟩ := mem_inter.mp p
  obtain ⟨k,l⟩ := mem_inter.mp q
  obtain ⟨w,u,t⟩ := h.via ne (fun g => T.ind.away (mem_sdiff.mp i).1 g (mem_sdiff.mp k).1)
  have g : w ∈ add T S ∩ add R U :=
    mem_inter.mpr ⟨forced81 h d i k ne u t,forced81 h e j l ne u t⟩
  rw [one,mem_singleton] at g
  exact g ▸ G.sym u
#print axioms forced81
#print axioms closure81
#print axioms pencil81
end Shortcuts.Horizon.Trade
