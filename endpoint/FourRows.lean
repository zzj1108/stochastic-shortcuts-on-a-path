import LocalGate
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Cell Shortcuts.Spectrum
inductive Row | A | B | C | D deriving DecidableEq, Repr
namespace Row
def parity : Row → ℤ | A | B => 0 | C | D => 1
def dir : Row → ℤ | A | C => -1 | B | D => 1
def shift : Row → ℤ | A => 2 | B => 0 | C | D => 1
def lag : Row → ℤ | A | D => 2 | B | C => 0
def N (j : Row) (h : ℤ) := match j with
  | A => -8*h-1 | B => 8*h-1 | C => 8*h+1 | D => 1-8*h
def loss8 (j : Row) (z w : ℤ) := match j with
  | A => -Pell.norm z w-1 | B => Pell.norm z w+1
  | C => Pell.norm z w-1 | D => 1-Pell.norm z w
def joint8 (j : Row) (z w : ℤ) := match j with
  | A => 2*(w+1)*(z-w) | B => (z+1)*(2*w-z-1)
  | C => (z-1)*(2*w-z-1) | D => 2*w*(z+1-w)
theorem loss_eq (j : Row) (z w h : ℤ) :
    j.loss8 z w=8*h ↔ Pell.norm z w=j.N h := by
  cases j <;> simp only [loss8,N] <;> omega
end Row

structure Fit {n : ℕ} {t : ℝ} (f : Frame n t) (j : Row) (z w : ℤ) : Prop where
  par : (n:ℤ)%2=j.parity
  dir : f.s=j.dir
  k : (f.k:ℤ)=z+j.shift
  size : (n:ℤ)=z+w+j.lag

variable {n : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}
theorem fit_exists (g : Frame n t) : ∃ r z w, Fit g r z w ∧ 0<z ∧ 0<w := by
  have m := g.room; unfold Frame.m at m
  have hn := g.form
  have aux (r : Row) (a : (n:ℤ)%2=r.parity) (b : g.s=r.dir) :
      ∃ r z w, Fit g r z w ∧ 0<z ∧ 0<w := by
    have q : 0≤r.shift ∧ r.shift≤2 ∧ r.lag≤2 := by cases r <;> decide
    exact ⟨r,g.k-r.shift,(n:ℤ)-(g.k-r.shift)-r.lag,⟨a,b,by omega,by omega⟩,by omega,by omega⟩
  rcases g.sign with h|h <;> by_cases p : (n:ℤ)%2=0
  · exact aux .B p h
  · exact aux .D (by change (n:ℤ)%2=1;omega) h
  · exact aux .A p h
  · exact aux .C (by change (n:ℤ)%2=1;omega) h

def Pair (g : Frame n t) (j : Row) (z w : ℤ) := ∃ a b : Profile,
  g.Rep (start ((n:ℤ)%2)) a ∧ g.Rep (finish ((n:ℤ)%2)) b ∧
  j.loss8 z w=8*((a.solo:ℤ)-b.solo) ∧ j.joint8 z w=8*((b.joint:ℤ)-a.joint)

private theorem mirror (q u v : Chord n) (a : reflChord q=q) (b : reflChord u=v)
    (h : chordGain u=chordGain v) : profile q v=profile q u := by
  have e := joint_reflect q u
  rw [a,b] at e
  have g : (profile q v).solo=(profile q u).solo := by rw [singles,singles,h]
  cases hx : profile q v; cases hy : profile q u
  rw [hx,hy] at e g; simp only [Profile.mk.injEq]; exact ⟨g,e⟩

private theorem triCast (m : ℕ) (hm : 2≤m) :
    2*(tri m:ℤ)=(m:ℤ)*(m-1) := by
  have h := congrArg (fun k : ℕ => (k:ℤ)) (twice_tri m)
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_sub (show 1≤m by omega),Int.natCast_one] at h
  linarith

private theorem rowA (hf : Fit f .A z w) : Pair f .A z w := by
  obtain ⟨par,sg,kk,ns⟩ := hf
  simp only [Row.dir,Row.parity,Row.shift,Row.lag] at par sg kk ns
  have room := f.room; unfold Frame.m at room
  have form := f.form
  let a : Fin n := ⟨f.l,by omega⟩
  let b : Fin n := ⟨n-1-a.val,by dsimp [a];omega⟩
  let c : Fin n := ⟨a.val+1,by dsimp [a];omega⟩
  let d : Fin n := ⟨b.val-1,by dsimp [a,b];omega⟩
  let m := (b.val-a.val)/2
  have hh : a.val+4≤b.val := by dsimp [a,b];omega
  have hn : n=a.val+b.val+1 := by dsimp [a,b];omega
  have hc : c.val=a.val+1 := rfl
  have hd : d.val=b.val-1 := rfl
  have ha : f.l=a.val := rfl
  have hm : 2≤m := by unfold m;omega
  have hb : b.val=a.val+2*m+1 := by unfold m;omega
  have zz : z=2*(m:ℤ)-1 := by omega
  have ww : w=2*(a.val:ℤ)+1 := by omega
  obtain ⟨x,y,uv⟩ := even_norms a b c d m hm hb hn hc hd
  have re := mirror (a,b) (a,d) (c,b)
    (by apply Prod.ext <;> apply Fin.ext <;> dsimp [reflChord,reflStation]; omega)
    (by apply Prod.ext <;> apply Fin.ext <;> dsimp [reflChord,reflStation]; omega) uv
  obtain ⟨qe',ee',qr'⟩ := f.allRep (a,b) (a,d) (c,b) (c,d)
    (by dsimp [legalSingle];omega) (by dsimp [legalSingle];omega) (by dsimp [legalSingle];omega) (by dsimp [legalSingle];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by dsimp [imbalance,tailR];omega)
    (by dsimp [imbalance,tailR];omega)
    (by dsimp [imbalance,tailR];omega)
    (by dsimp [imbalance,tailR];omega) re
  have joint := (four_gains a b c d hh hn hc hd).1
  rw [show (b.val-a.val-1)/2=m by omega] at joint
  have hj := congrArg (fun k : ℕ => (k:ℤ)) joint
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,Int.natCast_sub (show 1≤m by omega)] at hj
  unfold Pair;rw [par];simp only [start,finish,if_true,if_false,one_ne_zero]
  refine ⟨_,_,qe',ee',?_,?_⟩
  · rw [zz,ww];simp only [Row.loss8,singles,Int.natCast_add];omega
  · rw [zz,ww];simp only [Row.joint8]
    
    
    linarith only [hj,triCast m hm]

private theorem rowB (hf : Fit f .B z w) : Pair f .B z w := by
  obtain ⟨par,sg,kk,ns⟩ := hf
  simp only [Row.dir,Row.parity,Row.shift,Row.lag] at par sg kk ns
  have room := f.room; unfold Frame.m at room
  have form := f.form
  let a : Fin n := ⟨f.l-1,by omega⟩
  let b : Fin n := ⟨n-1-a.val,by dsimp [a];omega⟩
  let c : Fin n := ⟨a.val+1,by dsimp [a];omega⟩
  let d : Fin n := ⟨b.val-1,by dsimp [a,b];omega⟩
  let m := (b.val-a.val)/2
  have hh : a.val+4≤b.val := by dsimp [a,b];omega
  have hn : n=a.val+b.val+1 := by dsimp [a,b];omega
  have hc : c.val=a.val+1 := rfl
  have hd : d.val=b.val-1 := rfl
  have ha : f.l=c.val := by dsimp [a,c];omega
  have hm : 2≤m := by unfold m;omega
  have hb : b.val=a.val+2*m+1 := by unfold m;omega
  have zz : z=2*(m:ℤ)-1 := by omega
  have ww : w=2*(a.val:ℤ)+3 := by omega
  obtain ⟨x,y,uv⟩ := even_norms a b c d m hm hb hn hc hd
  have re := mirror (c,d) (a,d) (c,b)
    (by apply Prod.ext <;> apply Fin.ext <;> dsimp [reflChord,reflStation] <;> omega)
    (by apply Prod.ext <;> apply Fin.ext <;> dsimp [reflChord,reflStation]; omega) uv
  obtain ⟨qe',ee',qr'⟩ := f.allRep (c,d) (a,d) (c,b) (a,b)
    (by dsimp [legalSingle];omega) (by dsimp [legalSingle];omega) (by dsimp [legalSingle];omega) (by dsimp [legalSingle];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by dsimp [imbalance,tailR];omega)
    (by dsimp [imbalance,tailR];omega)
    (by dsimp [imbalance,tailR];omega)
    (by dsimp [imbalance,tailR];omega) re
  have joint := (four_gains a b c d hh hn hc hd).2.1
  rw [show (b.val-a.val-1)/2=m by omega] at joint
  have hj := congrArg (fun k : ℕ => (k:ℤ)) joint
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,Int.natCast_sub (show 1≤m by omega)] at hj
  unfold Pair;rw [par];simp only [start,finish,if_true,if_false,one_ne_zero]
  refine ⟨_,_,qe',ee',?_,?_⟩
  · rw [zz,ww];simp only [Row.loss8,singles,Int.natCast_add];omega
  · rw [zz,ww];simp only [Row.joint8]
    
    change (_:ℤ) + (tri m:ℤ) = _ at hj
    linarith only [hj,triCast m hm]

private theorem rowC (hf : Fit f .C z w) : Pair f .C z w := by
  obtain ⟨par,sg,kk,ns⟩ := hf
  simp only [Row.dir,Row.parity,Row.shift,Row.lag] at par sg kk ns
  have room := f.room; unfold Frame.m at room
  have form := f.form
  let a : Fin n := ⟨f.l,by omega⟩
  let b : Fin n := ⟨n-1-a.val,by dsimp [a];omega⟩
  let c : Fin n := ⟨a.val+1,by dsimp [a];omega⟩
  let d : Fin n := ⟨b.val-1,by dsimp [a,b];omega⟩
  let m := (b.val-a.val)/2
  have hh : a.val+4≤b.val := by dsimp [a,b];omega
  have hn : n=a.val+b.val+1 := by dsimp [a,b];omega
  have hc : c.val=a.val+1 := rfl
  have hd : d.val=b.val-1 := rfl
  have ha : f.l=a.val := rfl
  have hm : 2≤m := by unfold m;omega
  have hb : b.val=a.val+2*m := by unfold m;omega
  have zz : z=2*(m:ℤ)-1 := by omega
  have ww : w=2*(a.val:ℤ)+2 := by omega
  obtain ⟨x,y,uv⟩ := odd_norms a b c d m hm hb hn hc hd
  have re := mirror (a,b) (a,d) (c,b)
    (by apply Prod.ext <;> apply Fin.ext <;> dsimp [reflChord,reflStation]; omega)
    (by apply Prod.ext <;> apply Fin.ext <;> dsimp [reflChord,reflStation]; omega) uv
  obtain ⟨qe',ee',qr'⟩ := f.allRep (a,b) (a,d) (c,b) (c,d)
    (by dsimp [legalSingle];omega) (by dsimp [legalSingle];omega) (by dsimp [legalSingle];omega) (by dsimp [legalSingle];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by dsimp [imbalance,tailR];omega)
    (by dsimp [imbalance,tailR];omega)
    (by dsimp [imbalance,tailR];omega)
    (by dsimp [imbalance,tailR];omega) re
  have joint := (four_gains a b c d hh hn hc hd).2.2.1
  rw [show (b.val-a.val-1)/2=m-1 by omega] at joint
  have hj := congrArg (fun k : ℕ => (k:ℤ)) joint
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,Int.natCast_sub (show 1≤m by omega)] at hj
  unfold Pair;rw [par];simp only [start,finish,if_true,if_false,one_ne_zero]
  refine ⟨_,_,qr',qe',?_,?_⟩
  · rw [zz,ww];simp only [Row.loss8,singles,Int.natCast_add];omega
  · rw [zz,ww];simp only [Row.joint8]
    
    change (_:ℤ) + (tri m:ℤ) = _ at hj
    linarith only [hj,triCast m hm]

private theorem rowD (hf : Fit f .D z w) : Pair f .D z w := by
  obtain ⟨par,sg,kk,ns⟩ := hf
  simp only [Row.dir,Row.parity,Row.shift,Row.lag] at par sg kk ns
  have room := f.room; unfold Frame.m at room
  have form := f.form
  let a : Fin n := ⟨f.l-1,by omega⟩
  let b : Fin n := ⟨n-1-a.val,by dsimp [a];omega⟩
  let c : Fin n := ⟨a.val+1,by dsimp [a];omega⟩
  let d : Fin n := ⟨b.val-1,by dsimp [a,b];omega⟩
  let m := (b.val-a.val)/2
  have hh : a.val+4≤b.val := by dsimp [a,b];omega
  have hn : n=a.val+b.val+1 := by dsimp [a,b];omega
  have hc : c.val=a.val+1 := rfl
  have hd : d.val=b.val-1 := rfl
  have ha : f.l=c.val := by dsimp [a,c];omega
  have hm : 2≤m := by unfold m;omega
  have hb : b.val=a.val+2*m := by unfold m;omega
  have zz : z=2*(m:ℤ)-3 := by omega
  have ww : w=2*(a.val:ℤ)+2 := by omega
  obtain ⟨x,y,uv⟩ := odd_norms a b c d m hm hb hn hc hd
  have re := mirror (c,d) (a,d) (c,b)
    (by apply Prod.ext <;> apply Fin.ext <;> dsimp [reflChord,reflStation] <;> omega)
    (by apply Prod.ext <;> apply Fin.ext <;> dsimp [reflChord,reflStation]; omega) uv
  obtain ⟨qe',ee',qr'⟩ := f.allRep (c,d) (a,d) (c,b) (a,b)
    (by dsimp [legalSingle];omega) (by dsimp [legalSingle];omega) (by dsimp [legalSingle];omega) (by dsimp [legalSingle];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by simp only [Frame.idx,span,sg,neg_one_mul,one_mul];omega)
    (by dsimp [imbalance,tailR];omega)
    (by dsimp [imbalance,tailR];omega)
    (by dsimp [imbalance,tailR];omega)
    (by dsimp [imbalance,tailR];omega) re
  have joint := (four_gains a b c d hh hn hc hd).2.2.2
  rw [show (b.val-a.val-1)/2=m-1 by omega] at joint
  have hj := congrArg (fun k : ℕ => (k:ℤ)) joint
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,Int.natCast_sub (show 1≤m by omega)] at hj
  unfold Pair;rw [par];simp only [start,finish,if_true,if_false,one_ne_zero]
  refine ⟨_,_,qr',qe',?_,?_⟩
  · rw [zz,ww];simp only [Row.loss8,singles,Int.natCast_add];omega
  · rw [zz,ww];simp only [Row.joint8]
    rw [swapProfile (c,d) (a,b)]
    
    linarith only [hj,triCast m hm]

theorem represented (hf : Fit f j z w) : Pair f j z w := by
  cases j
  · exact rowA hf
  · exact rowB hf
  · exact rowC hf
  · exact rowD hf
#print axioms represented
end Ends
