import Pairs
namespace Path909
open Capacity909 Star908
variable {G : Graph}

theorem uniq (l : List Arc) (f : Arc → Nat) (nd : (l.map Arc.site).Nodup)
    (bits : ∀ x, f x≤1)
    (apart : ∀ x y, f x=1 → f y=1 → x.site=y.site) : total l f≤1 := by
  induction l with
  | nil => simp [total]
  | cons a t ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    change f a + total t f ≤1
    by_cases ha : f a=1
    · have z := sumEq t f (fun _ => 0) (by
        intro y hy
        change f y=0
        have ne : f y≠1 := by
          intro h
          exact nd.1 (List.mem_map.mpr ⟨y,hy,(apart a y ha h).symm⟩)
        have := bits y
        omega)
      rw [z,constant]
      omega
    · have := ih nd.2
      have := bits a
      omega

theorem one (L : List Arc) (x y : Arc) (nd : (L.map Arc.site).Nodup)
    (ne : x.site≠y.site)
    (hit : G.adj x.site y.site ∨ ∃ u∈L, G.adj x.site u.site ∧ G.adj y.site u.site) :
    edge G y x + walks (edge G) L x y=1 := by
  have on : ∀ u, edge G x u * edge G y u=1 ↔
      G.adj x.site u.site ∧ G.adj y.site u.site := by
    intro u
    unfold edge
    split <;> split <;> simp [*]
  have lim := uniq L (fun u => edge G x u*edge G y u) nd (by
    intro u
    change edge G x u*edge G y u≤1
    have := binary G y u
    rcases show edge G x u=0 ∨ edge G x u=1 by have := binary G x u; omega with h|h <;>
      rw [h] <;> omega) (by
    intro u v a b
    obtain ⟨s,t⟩ := (on u).mp a
    obtain ⟨c,d⟩ := (on v).mp b
    exact G.square ne s t c d)
  rw [symm G y x]
  unfold walks
  rcases hit with e|⟨u,hu,a,b⟩
  · have z := sumEq L (fun u => edge G x u*edge G y u) (fun _ => 0) (by
      intro u _
      change edge G x u*edge G y u=0
      have bad := G.triangle e (d:=u.site)
      unfold edge
      split <;> split <;> first | rfl | omega | (exfalso; apply bad <;> assumption))
    rw [z,constant,Nat.mul_zero,Nat.add_zero]
    exact if_pos e
  · have bad : ¬G.adj x.site y.site := fun e => G.triangle e b a
    have zero : edge G x y=0 := if_neg bad
    have ge := sumMember L u (fun v => edge G x v*edge G y v) hu
    change edge G x u*edge G y u≤_ at ge
    rw [(on u).mpr ⟨a,b⟩] at ge
    omega

theorem separated (A I : List Arc) (x y : Arc)
    (nd : ((A++I).map Arc.site).Nodup) (ne : x.site≠y.site)
    (hit : G.adj x.site y.site ∨
      ∃ u∈A++I, G.adj x.site u.site ∧ G.adj y.site u.site) :
    edge G y x + walks (edge G) A x y + walks (edge G) I x y = 1 := by
  have r := one (A++I) x y nd ne hit
  have add : ∀ l t : List Nat, (l++t).sum=l.sum+t.sum := by
    intro l t
    induction l with
    | nil => simp
    | cons x l ih => simp [ih,Nat.add_assoc]
  simp only [walks,total,List.map_append,add] at *
  omega
end Path909

#print axioms Path909.uniq
#print axioms Path909.one
#print axioms Path909.separated
