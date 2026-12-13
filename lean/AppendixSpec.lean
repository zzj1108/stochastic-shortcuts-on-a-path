import TableMethod
set_option autoImplicit false
namespace Shortcuts.Cert

/-- Finite coordinates and exact integer entries of a row with an interior switch. -/
structure CrossingRow (n : Nat) (e f g h : Chord n)
    (S T U V numerator denominator : Nat) : Prop where
  first : FirstCertificate n (profile e f) (profile g h) (S-U) (V-T)
  initialLegal : valid e f=true
  nextLegal : valid g h=true
  initialScores : profile e f=⟨S,T⟩
  nextScores : profile g h=⟨U,V⟩
  reduced : numerator*((S-U)+(V-T))=denominator*(S-U) ∧ Nat.gcd numerator denominator=1 ∧ 0<denominator

/-- For a blank breakpoint column the same feasible layout is optimal on [0,1]. -/
structure ConstantRow (n : Nat) (e f : Chord n) (S T : Nat) : Prop where
  legal : valid e f=true
  scores : profile e f=⟨S,T⟩
  dominates : ∀ g h : Chord n, valid g h=true → ∀ on off,
    score (profile g h) on off≤score (profile e f) on off

theorem certify_crossing (a : Sample) (U V num den : Nat) (hn : a.n≤60) (q e f g h : Chord a.n)
    (qr : raw q=a.q) (mq : chordGain q=a.M) (w : total (@pathDist a.n)=a.W)
    (m : (edgeList a.n).all (fun x=>decide (value a.n x≤a.M))=true)
    (rows : ∀ z∈a.active,a.check z a.active=true)
    (v0 : valid e f=true) (v1 : valid g h=true) (p : profile e f=⟨a.S,a.T⟩)
    (p1 : profile g h=⟨U,V⟩) (dif : U+a.L=a.S ∧ V=a.T+a.H)
    (pos : 0<a.L ∧ 0<a.H)
    (frac : num*(a.L+a.H)=den*a.L ∧ Nat.gcd num den=1 ∧ 0<den) :
    CrossingRow a.n e f g h a.S a.T U V num den := by
  have c:=crossing_at_data a hn q e f g h qr mq w m rows v0 v1 p (by rw [p1];exact dif) pos
  have d1 : a.S-U=a.L := by omega
  have d2 : V-a.T=a.H := by omega
  exact ⟨by rw [d1,d2];exact c,v0,v1,p,p1,by rw [d1,d2];exact frac⟩

end Shortcuts.Cert
