import Pairs
import Joint
set_option maxHeartbeats 5000000
namespace Coupled909
open Star908 Repair908 Costs908 Joint908 Capacity909

-- Colour masks i and i XOR p agree on the source and disagree on
-- every replacement shift seen in the exceptional row.
def flipMask (i p : Fin 8) : Fin 8 := ⟨(i.val ^^^ p.val)%8, by omega⟩
def err (i v : Fin 8) := 1-scalar i.val v.val
theorem complement : ∀ i p v : Fin 8, scalar p.val v.val=1 →
    err i v + err (flipMask i p) v=1 := by decide +kernel

theorem paired (i p : Fin 8) (l : List (Fin 8))
    (h : ∀ x∈l, scalar p.val x.val=1) :
    total l (err i)+total l (err (flipMask i p))=l.length := by
  rw [←plus]
  rw [sumEq l _ (fun _ => 1) (fun x hx => complement i p x (h x hx)),constant]
  omega

theorem masks : ∀ a p : Fin 8, a.val≠0 → p.val≠0 → scalar p.val a.val=0 →
    let L := (List.finRange 8).filter (fun i => scalar i.val a.val == 1)
    L.length=4 ∧ L.all (fun i =>
      decide (flipMask i p ≠ i ∧ flipMask (flipMask i p) p=i ∧ flipMask i p ∈ L))=true :=
  by decide +kernel

-- The list l contains the actual new shifts at the S.length altered
-- positions of the one originally noncrossing row.
structure Bridge (c : Projection) (p : Column) (G : Graph) where
  frame : Frame G
  d : Link c p
  mask : Fin 8
  left : Fin 8
  right : Fin 8
  l : List (Fin 8)
  len : l.length=frame.S.length
  cross : ∀ x∈l, scalar mask.val x.val=1
  fee1 : d.i=total l (err left)
  fee2 : d.j=total l (err (flipMask left mask))
  fee3 : d.k=total l (err right)
  fee4 : d.l=total l (err (flipMask right mask))

theorem two (s i j t u : Nat) (a : 34≤s) (b : i+j=s)
    (x : 56+i≤t) (y : 56+j≤u) (h : t%4=0) (k : u%4=0) : 148≤t+u := by omega

variable {G : Graph}
theorem coupled (c : Projection) (p : Column) (h : p.m=4) (d : Bridge c p G) :
    129≤c.errors ∧ (c.errors=129 →
      d.frame.H.length=22 ∧ d.frame.S.length=34 ∧ p.t=68 ∧ d.d.a.t=76 ∧ d.d.b.t=76 ∧
      d.d.u.t+d.d.v.t=148 ∧ d.d.w.t+d.d.z.t=148) := by
  have eq := (same (d.d.roster.map Column.t))
  change total c.xs Column.t = _ at eq
  rw [c.tests] at eq
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at eq
  have m := d.d.through
  have fa := charges d.d.a
  have fb := charges d.d.b
  have aa := fa.2.2.2.2.2.1 (by omega)
  have bb := fb.2.2.2.2.2.1 (by omega)
  have part := d.frame.partition
  have z := cap d.frame
  have amount : 34≤d.frame.S.length := by omega
  have pair1 : d.d.i+d.d.j=d.frame.S.length := by
    rw [d.fee1,d.fee2,paired _ _ _ d.cross,d.len]
  have pair2 : d.d.k+d.d.l=d.frame.S.length := by
    rw [d.fee3,d.fee4,paired _ _ _ d.cross,d.len]
  have uv := two _ _ _ _ _ amount pair1 (d.d.u.capacity _ d.d.iu)
    (d.d.v.capacity _ d.d.jv) d.d.u.quarter d.d.v.quarter
  have wz := two _ _ _ _ _ amount pair2 (d.d.w.capacity _ d.d.kw)
    (d.d.z.capacity _ d.d.lz) d.d.w.quarter d.d.z.quarter
  have t := d.d.shared
  omega

theorem main (c : Projection) (r : c.r=5)
    (realize : c.used=5 → ∀ p∈c.xs, p.m=4 → Nonempty (Bridge c p G)) :
    129≤c.errors ∧ 129≤c.changes := by
  have z := c.moved
  rcases splitFive c r with a|⟨k,p,h,x⟩
  · omega
  · obtain ⟨d⟩ := realize k p h x
    have := (coupled c p x d).1
    omega

end Coupled909

#print axioms Coupled909.complement
#print axioms Coupled909.paired
#print axioms Coupled909.masks
#print axioms Coupled909.two
#print axioms Coupled909.coupled
#print axioms Coupled909.main
