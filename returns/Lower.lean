import Windows
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

namespace Fractions
namespace Chain
variable {N m : ℕ} (s : Chain N m)

def home (_s : Chain N m) := anchor (3*N)
def away (i : ℕ) := spike N (s.point i) (s.point (i+1))
def field (v : Profile) := v=s.home ∨ ∃ i, i<m ∧ v=s.away i
def x (i : ℕ) := ratio (s.point i)
def y (i : ℕ) := ratio (mid (s.point i) (s.point (i+1)))

theorem games (v : Profile) (h : s.field v) : symmetricGame (72*N^2) v := by
  rw [show 72*N^2=8*(3*N)^2 by ring]
  rcases h with eq|⟨i,l,eq⟩
  · rw [eq];exact anchor_game _
  · rw [eq]
    exact rival_game (mix_box (s.good _ l.le) (s.good _ l)) (mix_box (s.good _ l) (s.good _ l.le))

theorem domain (i : ℕ) (l : i≤m) : 0<s.x i ∧ s.x i<1 := between (s.good _ l)
theorem ordered (i j : ℕ) (h : i≤j) (k : j≤m) : s.x i≤s.x j := by
  rcases h.eq_or_lt with eq|l
  · exact eq ▸ le_rfl
  · exact (s.inc i j l k).le

theorem cut (i : ℕ) (l : i<m) : s.x i < s.y i ∧ s.y i<s.x (i+1) :=
  middle (s.good i l.le) (s.good (i+1) l) (s.inc _ _ (by omega) l)

theorem win (i : ℕ) (l : i<m) : s.home.gain (s.y i)<(s.away i).gain (s.y i) :=
  inside (s.good i l.le) (s.good (i+1) l) (s.inc _ _ (by omega) l)

theorem lose (i : ℕ) (l : i<m) {z : ℝ} (p : 0<z) (out : z≤s.x i ∨ s.x (i+1)≤z) :
    (s.away i).gain z<s.home.gain z :=
  outside (s.good i l.le) (s.good (i+1) l) (s.inc _ _ (by omega) l) p out

theorem distinct (i : ℕ) (h : i<m) : s.home ≠ s.away i := by
  intro eq
  have w := s.win i h; rw [eq] at w; exact lt_irrefl _ w

theorem first (i : ℕ) (l : i≤m) : Leads s.field s.home (s.x i) := by
  refine ⟨Or.inl rfl,?_⟩
  intro v hv ne
  rcases hv with eq|⟨j,jm,rfl⟩
  · contradiction
  apply s.lose _ jm (s.domain i l).1
  rcases le_or_gt i j with h|h
  · exact Or.inl (s.ordered _ _ h jm.le)
  · exact Or.inr (s.ordered _ _ h l)

theorem separate (i j : ℕ) (a : i<m) (b : j<m) (ne : i≠j) :
    (s.away j).gain (s.y i) < s.home.gain (s.y i) := by
  have h := s.cut i a
  apply s.lose _ b ((s.domain _ a.le).1.trans h.1)
  rcases lt_or_gt_of_ne ne with d|d
  · exact Or.inl (h.2.le.trans (s.ordered _ _ d b.le))
  · exact Or.inr ((s.ordered _ _ d a.le).trans h.1.le)

theorem inject (i j : ℕ) (a : i<m) (b : j<m) (eq : s.away i=s.away j) : i=j := by
  by_contra ne
  have h := (s.separate i j a b ne).trans (s.win i a)
  rw [eq] at h;exact lt_irrefl _ h

theorem second (i : ℕ) (l : i<m) : Leads s.field (s.away i) (s.y i) := by
  refine ⟨Or.inr ⟨i,l,rfl⟩,?_⟩
  intro v hv ne
  rcases hv with rfl|⟨j,jm,rfl⟩
  · exact s.win i l
  exact (s.separate i j l jm (by rintro rfl;contradiction)).trans (s.win i l)

theorem reentries : Returns s.field s.home s.x s.y m := by
  refine ⟨s.domain,?_,?_⟩
  · intro i l
    have h := s.first i l
    refine ⟨h.1,?_⟩
    intro v hv
    by_cases eq : v=s.home
    · exact eq ▸ le_rfl
    · exact (h.2 v hv eq).le
  · intro i l
    refine ⟨(s.cut i l).1,(s.cut i l).2,?_⟩
    intro w
    exact (not_le.mpr (s.win i l)) (w.2 _ (s.second i l).1)

def time (i : ℕ) := if i%2=0 then s.x (i/2) else s.y (i/2)
def winner (i : ℕ) := if i%2=0 then s.home else s.away (i/2)

theorem switches : Changes s.field s.winner s.time (2*m) := by
  constructor
  · intro i l
    unfold time;split
    · exact s.domain _ (by omega)
    · have t := s.cut (i/2) (by omega)
      exact ⟨(s.domain _ (by omega : i/2≤m)).1.trans t.1,
        t.2.trans (s.domain _ (by omega : i/2+1≤m)).2⟩
  · intro i l
    unfold winner time;split
    · exact s.first _ (by omega)
    · exact s.second _ (by omega)
  · intro i l
    have k := s.cut (i/2) (by omega)
    have u := s.distinct (i/2) (by omega)
    by_cases h : i%2=0
    · simp only [winner,time,h,if_true,if_neg (show (i+1)%2≠0 by omega),
        show (i+1)/2=i/2 by omega]
      exact ⟨k.1,u⟩
    · simp only [winner,time,if_neg h,if_pos (show (i+1)%2=0 by omega),
        show (i+1)/2=i/2+1 by omega]
      exact ⟨k.2,u.symm⟩

end Chain

theorem many (N : ℕ) (h : 2≤N) :
    ∃ m, N^2 ≤ 4*(m+1) ∧ ∃ s : Chain N m,
      (∀ v, s.field v → symmetricGame (72*N^2) v) ∧
      Returns s.field s.home s.x s.y m ∧ Changes s.field s.winner s.time (2*m) := by
  obtain ⟨m,b,⟨s⟩⟩ := chain N h
  exact ⟨m,b,s,s.games,s.reentries,s.switches⟩

#print axioms Chain.inject
#print axioms many
end Fractions
end Reentry
