import GraphModel
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace Packed
open Finset

variable {n : Nat} {L : List P} {e f g : Edge}

def idx (e : Edge) := 18*e.1+e.2
def legal (n : Nat) (e f g : Edge) :=
  ok n e ∧ ok n f ∧ ok n g ∧ idx e < idx f ∧ idx f < idx g
def feasible (n : Nat) (v : P) := ∃ e f g, legal n e f g ∧ score n e f g=v

theorem mem_edges : e ∈ edges n ↔ ok n e := by
  rcases e with ⟨a,b⟩
  simp only [edges,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    Prod.mk.injEq,decide_eq_true_eq,ok]
  constructor
  · rintro ⟨i,_,j,⟨h,w⟩,rfl,rfl⟩;exact ⟨w,h⟩
  · rintro ⟨p,q⟩;exact ⟨a,by omega,b,⟨q,p⟩,rfl,rfl⟩

set_option maxHeartbeats 0 in
private theorem increasing : ∀ k : Fin 19,
    (edges k.val).Pairwise (fun a b=>idx a < idx b) := by decide +kernel

private theorem later {s t : List Edge} (d : (s++e::t).Pairwise (fun a b=>idx a < idx b))
    (h : f∈s++e::t) (r : idx e < idx f) : f∈t := by
  rcases List.mem_append.mp h with q|q
  · exact False.elim (not_lt.mpr r.le ((List.pairwise_append.mp d).2.2 f q e (by simp)))
  · rcases List.mem_cons.mp q with eq|v
    · subst f;omega
    · exact v

private theorem sliced {k : Nat} {s t : List Edge} (r : s.length<k)
    (h : slice n L e k (s++f::t)=true) (hg : g∈t) : check n L e f g=true := by
  induction s generalizing k with
  | nil =>
    cases k with
    | zero => omega
    | succ k => exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 g hg
  | cons a s ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [List.length_cons] at r
      rw [List.cons_append,slice,Bool.and_eq_true] at h
      exact ih (by omega) h.2

def upto (f : Nat → Prop) (k : Nat) := ∀ i, i<k → f i
theorem empty {f : Nat → Prop} : upto f 0 := by intro i h;omega
theorem grow {f : Nat → Prop} {k : Nat} (v : upto f k) (q : f k) : upto f (k+1) := by
  intro i h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with d|d
  · exact d.symm ▸ q
  · exact v i d

def tests (n : Nat) (L : List P) (m : Nat) :=
  upto (fun i => upto (fun j => part n L i j=true) ((m-3-i)/16+1)) (m-2)
def covers (n : Nat) (L : List P) :=
  ∀ p, feasible n p → ∃ q∈L, p.s≤q.s ∧ p.t≤q.t ∧ p.u≤q.u

theorem cover {m : Nat} (hn : n≤18) (length : (edges n).length=m) (test : tests n L m) :
    covers n L := by
  rintro _ ⟨e,f,g,⟨u,v,w,lt₁,lt₂⟩,rfl⟩
  have de := increasing ⟨n,by omega⟩
  change (edges n).Pairwise _ at de
  obtain ⟨a,t,eq⟩ := List.mem_iff_append.mp (mem_edges.mpr u)
  rw [eq] at de length
  have j := later de (eq ▸ mem_edges.mpr v) lt₁
  have k := later de (eq ▸ mem_edges.mpr w) (lt₁.trans lt₂)
  have dt := (List.pairwise_cons.mp (List.pairwise_append.mp de).2.1).2
  obtain ⟨b,r,eq'⟩ := List.mem_iff_append.mp j
  rw [eq'] at dt k length
  have z := later dt k lt₂
  have q : 0<r.length := List.length_pos_of_mem z
  simp only [List.length_append,List.length_cons] at length
  have y := test a.length (by omega) (b.length/16) (by omega)
  change part n L a.length (b.length/16)=true at y
  unfold part at y;rw [eq,List.drop_left,eq'] at y
  change slice n L e 16 ((b++f::r).drop (16*(b.length/16)))=true at y
  rw [List.drop_append_of_le_length (by omega)] at y
  have o := sliced (by rw [List.length_drop];omega) y z
  unfold check at o;rw [packed_score hn u v w,List.any_eq_true] at o
  simpa only [dom,Bool.and_eq_true,Nat.ble_eq,and_assoc,and_comm,and_left_comm] using o

#print axioms cover
end Packed
