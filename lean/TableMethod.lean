import PackedMargin
set_option autoImplicit false
namespace Shortcuts.Cert
abbrev Entry := Raw × Nat
def Sample.active (a : Sample) := (edgeList a.n).filterMap fun f=>
  if a.skip f then none else some (f,value a.n f)
theorem active_mem (a : Sample) (f : Raw) (mem:f∈edgeList a.n) (h:a.skip f=false) :
    (f,value a.n f)∈a.active := List.mem_filterMap.mpr ⟨f,mem,by simp [h]⟩

def Sample.pairCheck (a : Sample) (e f : Entry) (col : Nat → Nat) (joint : Raw → Nat) :=
  let s:=e.2+f.2
  let ok (ub : Nat) := decide (a.H*s+a.L*ub≤a.goal)
  decide (f.1.1*a.n+f.1.2≤e.1.1*a.n+e.1.2) ||
    (decide (s≤a.S) && (ok a.W ||
      ok (a.M+(a.n*(a.n-1)/2)*(rawCost e.1 a.q+rawCost f.1 a.q)) ||
      ok (e.2+fastCap (units width a.n) (col f.1.1) (col f.1.2)) || ok (joint f.1)))
def Sample.check (a : Sample) (e : Entry) (entries : List Entry) :=
  entries.all (fun f=>a.pairCheck e f (column a.n e.1) (jointPacked (metric a.n e.1) a.W))

theorem checked_envelope (a : Sample) (hn : a.n≤60) (q : Chord a.n) (qr : raw q=a.q)
    (hm : chordGain q=a.M) (hw : total (@pathDist a.n)=a.W)
    (cap : ∀ e : Chord a.n,legalSingle e → chordGain e≤a.M)
    (rows : ∀ e∈a.active,a.check e a.active=true) :
    ∀ i j : Chord a.n,valid i j=true →
      (profile i j).solo≤a.S ∧ score (profile i j) a.L a.H≤a.goal := by
  intro i j leg
  have good (i j : Chord a.n) (vi : legalSingle i) (vj : legalSingle j)
      (ord : (raw i).1*a.n+(raw i).2 < (raw j).1*a.n+(raw j).2) :
      (profile i j).solo≤a.S ∧ score (profile i j) a.L a.H≤a.goal := by
    let e:=raw i;let f:=raw j
    have ge:=value_eq i vi;have gf:=value_eq j vj
    have si:=singles i j
    have tj : (profile i j).joint≤a.W := by rw [←hw];exact Nat.sub_le _ _
    have skip (z : a.skip e=true ∨ a.skip f=true) :
        (profile i j).solo≤a.S ∧ score (profile i j) a.L a.H≤a.goal := by
      have ci:=cap i vi;have cj:=cap j vj
      rcases z with z|z <;> simp only [Sample.skip,decide_eq_true_eq,e,f,ge,gf] at z
      · have h : (profile i j).solo≤chordGain i+a.M := by omega
        exact ⟨by omega,Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ tj)) z.2⟩
      · have h : (profile i j).solo≤chordGain j+a.M := by omega
        exact ⟨by omega,Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ tj)) z.2⟩
    by_cases ei : a.skip e=true
    · exact skip (Or.inl ei)
    by_cases fj : a.skip f=true
    · exact skip (Or.inr fj)
    have mi:=active_mem a e (inEdges i vi) (Bool.eq_false_iff.mpr ei)
    have mj:=active_mem a f (inEdges j vj) (Bool.eq_false_iff.mpr fj)
    have chk:=List.all_eq_true.mp (rows _ mi) _ mj
    simp only [Sample.pairCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at chk
    rcases chk with k|⟨s,h⟩
    · exact False.elim (Nat.not_le_of_lt ord k)
    have sEq : value a.n e+value a.n f=(profile i j).solo := by simp only [e,f,ge,gf,si]
    rw [sEq] at s h
    refine ⟨s,?_⟩
    have lift (t : Nat) (ub:(profile i j).joint≤t) (z:a.H*(profile i j).solo+a.L*t≤a.goal) :
        score (profile i j) a.L a.H≤a.goal :=
      Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ub) _) z
    rcases h with ((h|h)|h)|h
    · exact lift _ tj h
    · have z:=sharp_total q i j
      change _≤chordGain q+(a.n*(a.n-1)/2)*(rawCost e (raw q)+rawCost f (raw q)) at z
      rw [qr,hm] at z;exact lift _ z h
    · rw [fastCap_ok e f hn j.1.isLt j.2.isLt,ge] at h
      exact lift _ (marginal_bound i j) h
    · rw [jointPacked_ok e f hn j.1.isLt j.2.isLt,joint_eq hw.symm i j] at h
      exact h
  obtain ⟨hi,hj,ne⟩:=(valid_iff i j).mp leg
  let key (e : Chord a.n):=e.1.val*a.n+e.2.val
  have kn : key i≠key j := by
    intro eq;have bound:=i.2.isLt;have bnd:=j.2.isLt
    have rem (t : Chord a.n) : key t%a.n=t.2.val := by
      dsimp [key];rw [Nat.mul_comm, Nat.mul_add_mod,Nat.mod_eq_of_lt t.2.isLt]
    have r:=congrArg (·%a.n) eq
    change key i%a.n=key j%a.n at r;rw [rem,rem] at r
    have x : i.1.val*a.n=j.1.val*a.n := by dsimp [key] at eq;omega
    have y:=Nat.eq_of_mul_eq_mul_right (by omega : 0<a.n) x
    exact ne (Prod.ext (Fin.ext y) (Fin.ext r))
  by_cases h : key i<key j
  · exact good i j hi hj h
  · rw [profile_swap];exact good j i hj hi (by change key j<key i;omega)

theorem crossing_at_data (a : Sample) (hn : a.n≤60) (q e f g h : Chord a.n)
    (qr : raw q=a.q) (mq : chordGain q=a.M) (w : total (@pathDist a.n)=a.W)
    (m : (edgeList a.n).all (fun x=>decide (value a.n x≤a.M))=true)
    (rows : ∀ z∈a.active,a.check z a.active=true)
    (v0 : valid e f=true) (v1 : valid g h=true) (p : profile e f=⟨a.S,a.T⟩)
    (p1 : (profile g h).solo+a.L=a.S ∧ (profile g h).joint=a.T+a.H) (pos : 0<a.L ∧ 0<a.H) :
    FirstCertificate a.n (profile e f) (profile g h) a.L a.H := by
  refine ⟨pos,⟨e,f,v0,rfl⟩,⟨g,h,v1,rfl⟩,?_,?_,?_⟩
  · rw [p];exact p1.1.symm
  · rw [p];exact p1.2
  · intro i j v;rw [p];exact checked_envelope a hn q qr mq w (max_from_list a m) rows i j v

end Shortcuts.Cert
