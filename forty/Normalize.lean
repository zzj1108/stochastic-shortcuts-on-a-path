import Mirror
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace Packed
open Fast
variable {e f g : Edge}

def special (e f g : Edge) :=
  ∃ a b c, (a,b,c)∈exceptions ∧ score 40 e f g=score 40 a b c ∧
    ([e,f,g].Perm [a,b,c] ∨ [e,f,g].Perm [flip a,flip b,flip c])

def valid (e f g : Edge) := bounds (score 40 e f g) ∨ special e f g

theorem before (p : valid f e g) (u : ok 40 e) (v : ok 40 f) (w : ok 40 g) : valid e f g := by
  unfold valid special
  rw [swapLeft u v w]
  rcases p with k|⟨a,b,c,m,d,z⟩
  · exact Or.inl k
  · refine Or.inr ⟨a,b,c,m,d,?_⟩
    have r := List.Perm.swap f e [g]
    exact z.imp (r.trans ·) (r.trans ·)

theorem after (p : valid e g f) (u : ok 40 e) (v : ok 40 f) (w : ok 40 g) : valid e f g := by
  unfold valid special
  rw [swapRight u v w]
  rcases p with k|⟨a,b,c,m,d,z⟩
  · exact Or.inl k
  · refine Or.inr ⟨a,b,c,m,d,?_⟩
    have r := (List.Perm.swap g f []).cons e
    exact z.imp (r.trans ·) (r.trans ·)

theorem key_ne (u : ok 40 e) (v : ok 40 f) (p : e≠f) : idx e ≠ idx f := by
  intro k
  unfold ok at u v;unfold idx at k
  have z : key e=key f := by omega
  apply p;apply Prod.ext <;> omega

theorem near (all : complete) (d : legal e f g) (k : nearSide e f g) : valid e f g := by
  obtain ⟨u,v,w,r,s,t⟩ := d
  have a := key_ne u v r
  have b := key_ne u w s
  have c := key_ne v w t
  have done {p q t : Edge} (i : ok 40 p) (j : ok 40 q) (l : ok 40 t)
      (z : idx p < idx q) (y : idx q < idx t) (h : nearSide p q t) : valid p q t := by
    rcases coverage all i j l z y h with r|r
    · exact Or.inl r
    · exact Or.inr ⟨p,q,t,r,rfl,Or.inl (List.Perm.refl _)⟩
  unfold nearSide at k
  rcases lt_or_gt_of_ne a with i|i
  · rcases lt_or_gt_of_ne c with j|j
    · exact done u v w i j k
    rcases lt_or_gt_of_ne b with l|l
    · exact after (done u w v l j (by unfold nearSide;omega)) u v w
    · exact after (before (done w u v l i (by unfold nearSide;omega)) u w v) u v w
  · rcases lt_or_gt_of_ne b with j|j
    · exact before (done v u w i j (by unfold nearSide;omega)) u v w
    rcases lt_or_gt_of_ne c with l|l
    · exact before (after (done v w u l j (by unfold nearSide;omega)) v u w) u v w
    · exact before (after (before (done w v u l i (by unfold nearSide;omega)) v w u) v u w) u v w

theorem reflectedLegal (d : legal e f g) : legal (flip e) (flip f) (flip g) := by
  obtain ⟨u,v,w,r,s,t⟩ := d
  have y {p q : Edge} (a : ok 40 p) (b : ok 40 q) (h : p≠q) : flip p≠flip q :=
    fun eq=> h ((back a).symm.trans ((congrArg flip eq).trans (back b)))
  exact ⟨good u,good v,good w,y u v r,y u w s,y v w t⟩

theorem outside (all : complete) (d : legal e f g) : valid e f g := by
  by_cases h : nearSide e f g
  · exact near all d h
  have u := d.1
  have v := d.2.1
  have w := d.2.2.1
  have r : nearSide (flip e) (flip f) (flip g) := by
    unfold nearSide at *
    have := invert u;have := invert v;have := invert w;omega
  have z := near all (reflectedLegal d) r
  have eq := mirrorScore u v w
  rcases z with k|⟨a,b,c,m,y,q⟩
  · exact Or.inl (eq ▸ k)
  · refine Or.inr ⟨a,b,c,m,eq.symm.trans y,?_⟩
    have p : ok 40 a ∧ ok 40 b ∧ ok 40 c := by
      have check : ∀ t∈exceptions, ok 40 t.1 ∧ ok 40 t.2.1 ∧ ok 40 t.2.2 := by
        unfold ok;decide +kernel
      exact check _ m
    rcases q with j|j
    · right
      simpa only [List.map_cons,List.map_nil,back u,back v,back w] using j.map flip
    · left
      simpa only [List.map_cons,List.map_nil,back u,back v,back w,back p.1,back p.2.1,back p.2.2] using j.map flip
#print axioms outside
end Packed
