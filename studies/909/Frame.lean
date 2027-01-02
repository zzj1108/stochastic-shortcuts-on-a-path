import Sums
set_option maxHeartbeats 5000000
namespace Capacity909
open Star908 T907 Classical
noncomputable section

def edge (G : Graph) (x y : Arc) : Nat := if G.adj x.site y.site then 1 else 0
def diff (x y : Arc) : Nat := if x.c=y.c then 0 else 1

theorem binary (G : Graph) (x y : Arc) : edge G x y≤1 := by
  unfold edge
  split <;> omega

theorem symm (G : Graph) (x y : Arc) : edge G x y=edge G y x := by
  have r : G.adj x.site y.site ↔ G.adj y.site x.site := ⟨G.rev,G.rev⟩
  unfold edge
  rw [r]

-- A projection of a full table to five specified rows.
-- A and I index the 29 remaining and 26 uniformly staying rows.
-- B indexes the four companion rows. strip x indexes the row of x.
-- H and S are the same-colour cells in the chosen row and companions.
structure Frame (G : Graph) where
  H : List Arc
  S : List Arc
  A : List Arc
  I : List Arc
  B : List Arc
  strip : Arc → List Arc
  colour : Pt → Nat
  partition : H.length+S.length=56
  hEven : H.length%2=0
  iSize : I.length=26*56
  sB : ∀ x∈S, x∈B
  bA : ∀ u∈B, u∈A
  sector : ∀ x∈S, ∀ u∈strip x, u∈B
  slotH : ∀ u∈A, deg (edge G) H u≤1
  slotS : ∀ u∈A, deg (edge G) S u≤4
  full : ∀ u∈A++I, Full G u
  readA : ∀ u, ∀ h : u∈A,
    26 + deg (edge G) H u + deg (edge G) S u +
    total (full u (List.mem_append_left I h)).ns (crossing colour) = 54
  readI : ∀ u, ∀ h : u∈I,
    25 + deg (edge G) H u + deg (edge G) S u +
    total (full u (List.mem_append_right A h)).ns (crossing colour) = 54
  liveH : ∀ x∈H, total A (edge G x)=28
  liveS : ∀ x∈S, total A (edge G x)=28
  fixedH : ∀ x∈H, total I (edge G x)=26
  fixedS : ∀ x∈S, total I (edge G x)=26
  bandH : ∀ x∈H, total B (edge G x)=4
  bandS : ∀ x∈S, total B (edge G x)=3
  localH : ∀ z∈S, ∀ x∈H, total (strip z) (edge G x)=1
  localS : ∀ z∈S, ∀ x∈S, total (strip z) (edge G x)=diff z x
  reach : ∀ x∈S, ∀ y∈S, x.c≠y.c →
    G.adj x.site y.site ∨ ∃ u∈A++I, G.adj x.site u.site ∧ G.adj y.site u.site

variable {G : Graph}
def b (d : Frame G) := deg (edge G) d.H
def q (d : Frame G) := deg (edge G) d.S

theorem parity (d : Frame G) (u : Arc) (h : u∈d.A) :
    (b d u + q d u)%2=0 := by
  have v := evenAt (d.full u (List.mem_append_left _ h)) d.colour
  have r := d.readA u h
  unfold b q
  omega

theorem bounds (d : Frame G) (u : Arc) (h : u∈d.A) :
    b d u≤q d u ∧ q d u*q d u + 3*b d u ≤4*q d u := by
  have s : b d u≤1 := d.slotH u h
  have t : q d u≤4 := d.slotS u h
  have z := parity d u h
  rcases show q d u=0 ∨ q d u=1 ∨ q d u=2 ∨ q d u=3 ∨ q d u=4 by omega with
    w|w|w|w|w <;> rw [w] <;> omega

theorem quiet (d : Frame G) :
    ∀ u∈d.I, b d u+q d u=1 := by
  have l : ∀ u∈d.I, 1≤b d u+q d u := by
    intro u hu
    have v := evenAt (d.full u (List.mem_append_right _ hu)) d.colour
    have r := d.readI u hu
    unfold b q
    omega
  have same : total d.I (fun _ => 1) = total d.I (fun u => b d u + q d u) := by
    rw [constant,plus]
    unfold b q
    rw [count _ _ _ _ d.fixedH,count _ _ _ _ d.fixedS,d.iSize]
    have := d.partition
    omega
  intro u h
  exact (allTight d.I (fun _ => 1) (fun u => b d u + q d u) l same u h).symm

theorem band (d : Frame G) : 4*d.H.length≤3*d.S.length := by
  have z := sumLe d.B (b d) (q d) (fun u h => (bounds d u (d.bA u h)).1)
  unfold b q at z
  rw [count _ _ _ _ d.bandH,count _ _ _ _ d.bandS] at z
  omega

theorem bandTight (d : Frame G) (h : 24≤d.H.length) :
    d.H.length=24 ∧ d.S.length=32 ∧ ∀ x∈d.B, q d x≤1 := by
  have := d.partition
  have r := band d
  have eq : total d.B (b d)=total d.B (q d) := by
    unfold b q
    rw [count _ _ _ _ d.bandH,count _ _ _ _ d.bandS]
    omega
  refine ⟨by omega, by omega, ?_⟩
  intro x hx
  have l := allTight d.B (b d) (q d)
    (fun u z => (bounds d u (d.bA u z)).1) eq x hx
  rw [←l]
  exact d.slotH x (d.bA x hx)

theorem demand (d : Frame G) (z : Arc) (hz : z∈d.S) :
    d.H.length≤total d.S (diff z) := by
  have w := sumLe (d.strip z) (b d) (q d)
    (fun u h => (bounds d u (d.bA u (d.sector z hz u h))).1)
  unfold b q deg at w
  rw [←exchange d.H (d.strip z) (edge G),←exchange d.S (d.strip z) (edge G)] at w
  rw [sumEq d.H _ (fun _ => 1) (d.localH z hz),constant,
    sumEq d.S _ (diff z) (d.localS z hz)] at w
  omega

end
end Capacity909

#print axioms Capacity909.binary
#print axioms Capacity909.symm
#print axioms Capacity909.parity
#print axioms Capacity909.bounds
#print axioms Capacity909.quiet
#print axioms Capacity909.band
#print axioms Capacity909.bandTight
#print axioms Capacity909.demand
