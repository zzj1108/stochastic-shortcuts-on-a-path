import UniformRates
set_option autoImplicit false
namespace Shortcuts
private theorem slow_envelope {n l m : Nat} (hn : n=2*(l+m+1)) (hm : 3≤m)
    (hc : n≤16*(min l m-2)) (hw : 2≤min l m-2) (hml : l+1≤m) (dg : Pell.twiceGap l m=0)
    (gap : chordGain (central l m hn)=chordGain (shorter l m hn)) :
    let a := profile (shorter l m hn) (mirrorShort l m hn)
    Initial n a ∧ ∀ e f : Chord n, valid e f=true → score (profile e f) 1 (6000*n)≤score a 1 (6000*n) := by
  let q := central l m hn;let u := shorter l m hn;let v := mirrorShort l m hn
  let a := profile u v;let b := profile q u
  have vEq : chordGain v=chordGain u := mirroredGain hn
  change chordGain q=chordGain u at gap
  have ss : b.solo=a.solo := by dsimp only [a,b];simp only [singles,vEq,gap]
  have jj : b.joint≤a.joint := by have h := jointBonus hn hml;change a.joint=b.joint+_ at h;omega
  have mq : chordGain q≤a.joint := by rw [gap];exact joint_ge_single u v
  have cmp (e f : Chord n) (legal : valid e f=true) :
      let z := profile e f
      z.solo≤a.solo ∧ (z.solo=a.solo → z.joint≤a.joint) ∧ score z 1 (6000*n)≤score a 1 (6000*n) := by
    let z := profile e f
    obtain ⟨he,hf,ne⟩ := (valid_iff e f).mp legal
    by_cases far : ordinary e l m hn ∨ ordinary f l m hn
    · obtain ⟨s,t⟩ := other_layout_bound hn hm hc hw (by omega) e f he hf far 0 (by decide) (by simpa using gap)
      change z.solo<b.solo at s
      change z.joint≤chordGain q+(6000*n)*(b.solo-z.solo) at t
      rw [ss] at s t
      change z.solo≤a.solo ∧ (z.solo=a.solo → z.joint≤a.joint) ∧ score z 1 (6000*n)≤score a 1 (6000*n)
      refine ⟨by omega,by omega,?_⟩
      by_cases lo : z.joint≤a.joint
      · exact boundScore z a _ _ (by omega) lo
      · apply (crossover a z (a.solo-z.solo) (z.joint-a.joint) 1 _ (by omega) (by omega)).2.mpr
        omega
    · have h := special_profiles hn e f ne (fun x=>far (Or.inl x)) (fun x=>far (Or.inr x))
      change profile e f=b ∨ profile e f=a at h
      rcases h with eq|eq <;> dsimp only <;> rw [eq]
      · exact ⟨by omega,by omega,boundScore _ _ _ _ (by omega) jj⟩
      · exact ⟨Nat.le_refl _,fun _=>Nat.le_refl _,Nat.le_refl _⟩
  have start : Initial n a := by
    refine ⟨⟨u,v,(centerLegal hn (by omega)).2,rfl⟩,?_,?_⟩
    · rintro z ⟨e,f,h,rfl⟩;exact (cmp _ _ h).1
    · rintro z ⟨e,f,h,rfl⟩;exact (cmp _ _ h).2.1
  exact ⟨start,fun e f h=>(cmp e f h).2.2⟩

theorem slow_orbit_first (i : Nat) (hi : sizeCut≤i) :
    let z := Pell.orbit (7,5) i
    let l := (Pell.leftTail z).toNat
    let m := (Pell.halfSpan z).toNat
    let n := 2*(l+m+1)
    let a := profile (shorter (n:=n) l m rfl) (mirrorShort l m rfl)
    ∃ b L H, FirstCertificate n a b L H ∧ H≤(6000*n)*L ∧ n*L≤upperConstant*H := by
  dsimp only
  let z := Pell.orbit (7,5) i
  let l := (Pell.leftTail z).toNat;let m := (Pell.halfSpan z).toNat
  let n := 2*(l+m+1)
  let a := profile (shorter (n:=n) l m rfl) (mirrorShort l m rfl)
  have i0 := Nat.le_trans (by decide : 200000≤sizeCut) hi
  have par := Pell.orbit_large (7,5) (Or.inl rfl) i i0
  dsimp only at par
  have gap := (orbit_graph_gap (7,5) (Or.inl rfl) i).2
  have d := (Pell.gap_sequences i).1
  have pos := Pell.positive_orbit (7,5) (by decide) (by decide) i
  change 0<z.1 ∧ 0<z.2 at pos
  have pl : 0≤Pell.leftTail z := by unfold Pell.leftTail;omega
  have pm : 0≤Pell.halfSpan z := by unfold Pell.halfSpan;omega
  have d0 : Pell.twiceGap (l : Int) (m : Int)=0 := by
    simpa only [l,m,Int.toNat_of_nonneg pl,Int.toNat_of_nonneg pm] using d
  obtain ⟨initial,stable⟩ := slow_envelope (n:=n) (l:=l) (m:=m) rfl par.2.1 par.2.2.2.1
    par.2.2.1 (by have h:=par.2.2.2.2.1;change l+1<m at h;omega) d0 (by simpa [l,m,z] using gap)
  have grow := (Pell.cone (s:=(7,5)) (by decide) (by decide) (by decide) (by decide) i).2.2
  change 5+2*(i : Int)≤z.2 at grow
  have cut : sizeCut≤n := by dsimp [n,l,Pell.leftTail];omega
  obtain ⟨w,fw,j,_⟩ := uniform_spoiler initial cut
  obtain ⟨b,L,H,c⟩ := first_exists initial ⟨w,fw,j⟩
  refine ⟨b,L,H,c,?_,(rate_bounds initial cut c).2⟩
  obtain ⟨e,f,v,eq⟩ := c.attainB
  have good := stable _ _ v;rw [eq] at good
  have bad := c.after 1 (6000*n)
  change H≤(6000*n)*L
  omega

theorem fast_scale (i : Nat) (hi : 200000≤i) :
    let z := Pell.orbit (21,15) i
    let l := (Pell.leftTail z).toNat
    let m := (Pell.halfSpan z).toNat
    let n := 2*(l+m+1)
    let D := 1+(l+1)*(m-l-1)
    D≤2*(n*n) ∧ n*n≤256*D := by
  dsimp only
  let z := Pell.orbit (21,15) i
  let l := (Pell.leftTail z).toNat;let m := (Pell.halfSpan z).toNat
  let n := 2*(l+m+1)
  have p := Pell.orbit_large (21,15) (Or.inr rfl) i hi
  dsimp only at p
  have left : n≤8*(l+1) := p.2.2.2.2.2.2.1
  have right : n≤32*(m-l-1) := p.2.2.2.2.2.2.2.2.2
  have bound := Nat.mul_le_mul left right
  rw [show 8*(l+1)*(32*(m-l-1))=256*((l+1)*(m-l-1)) by change _=(8*32)*_;ac_rfl] at bound
  have cap := Nat.mul_le_mul (by dsimp [n];omega : l+1≤n) (by dsimp [n];omega : m-l-1≤n)
  have pos : 0<n*n := Nat.mul_pos (by dsimp [n];omega) (by dsimp [n];omega)
  change 1+(l+1)*(m-l-1)≤2*(n*n) ∧ n*n≤256*(1+(l+1)*(m-l-1))
  omega

#print axioms slow_orbit_first
#print axioms fast_scale
end Shortcuts

