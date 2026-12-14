import FrameBridge
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PathLaw
open Shortcuts
namespace Frame
variable {n : ℕ} {t : ℝ} (f : Frame n t)

theorem tagged (e d : Chord n) (v : valid e d=true) : ok (f.tag e d) := by
  obtain ⟨h,k,u⟩ := (valid_iff ..).mp v
  obtain ⟨a,_,b⟩ := f.basic e h
  obtain ⟨c,_,g⟩ := f.basic d k
  apply key_ok a c
  by_contra! he
  apply u
  rw [he.1] at b
  have eq := he.2
  have le := e.2.isLt;have ld := d.2.isLt
  unfold span at b g;unfold imbalance tailR at eq
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem locate (q e : Chord n) (hq : bestSingle q) (he : moveCost e q≤radius) :
    f.Near e := by
  have hn := f.big;unfold cutoff at hn
  obtain ⟨_,_,_,y,z,w⟩ := optimal_endpoint_limits q hq (by omega)
  let b : ℝ := (n:ℝ)+2*q.1.val
  have z' : (b-34)*(b-34)≤2*((n:ℝ)*n) := by unfold b;exact_mod_cast z
  have w' : 2*((n:ℝ)*n)≤(b+34)*(b+34) := by unfold b;exact_mod_cast w
  have r : R*n*(R*n)=2*((n:ℝ)*n) := by linear_combination (n:ℝ)^2*rsq
  have s : 0≤R*n := mul_nonneg (by linarith [rb.1]) (by positivity)
  have y' : 0≤b-34 := by unfold b;exact_mod_cast y
  have a : b-34≤R*n := by nlinarith only [z',r,s,y',sq_nonneg (b-34-R*n)]
  have c : R*n≤b+34 := by nlinarith only [w',r,s,y',sq_nonneg (R*n-(b+34))]
  have lo := abs_le.mp f.approx.1
  unfold b at a c
  have mid : q.1.val≤f.l+22 ∧ f.l≤q.1.val+22 := by
    exact_mod_cast (show (q.1.val:ℝ)≤f.l+22 ∧ (f.l:ℝ)≤q.1.val+22 by
      constructor <;> linarith only [lo.1,lo.2,a,c])
  have bal := best_balanced q hq
  have qb := q.2.isLt;have g := f.form
  unfold imbalance tailR at bal
  unfold moveCost pathDist at he;unfold Near close rad m;omega

theorem realize (i u : ℤ) (a : |i|≤2) (b : |u|≤2) (p : i%2=u%2) :
    ∃ e : Chord n, legalSingle e ∧ f.Near e ∧ f.idx e=i ∧ imbalance e=u := by
  have k := f.form
  have m := f.room
  unfold Frame.m at m
  have h : 10≤rad := by unfold rad;omega
  simp only [abs_le] at a b
  let j := f.s*i
  have jh : -2≤j ∧ j≤2 ∧ j%2=u%2 ∧ f.s*j=i := by
    have tt : (-i)%2=i%2 := by
      have w : i= -2 ∨ i= -1 ∨ i=0 ∨ i=1 ∨ i=2 := by omega
      rcases w with rfl|rfl|rfl|rfl|rfl <;> decide
    unfold j;rcases f.sign with e|e
    · rw [e,one_mul,one_mul];exact ⟨a.1,a.2,p,rfl⟩
    · rw [e,neg_one_mul,neg_one_mul,neg_neg,tt]
      exact ⟨neg_le_neg a.2,by linarith [a.1],p,rfl⟩
  let x := ((f.l:ℤ)+(u-j)/2).toNat
  let y := ((f.l:ℤ)+f.k+(u+j)/2).toNat
  have eq : (x:ℤ)=(f.l:ℤ)+(u-j)/2 ∧ (y:ℤ)=(f.l:ℤ)+f.k+(u+j)/2 := by
    unfold x y;omega
  have xy : x+1<y := by omega
  have yn : y<n := by omega
  let e : Chord n := (⟨x,by omega⟩,⟨y,yn⟩)
  refine ⟨e,xy,?_,?_,?_⟩
  · dsimp [Near,close,e,Frame.m];omega
  · have w : (span e:ℤ)-f.k=j := by dsimp [span,e];omega
    unfold idx;rw [w];exact jh.2.2.2
  · dsimp [imbalance,tailR,e];omega

def has (z : Key) := ∃ e d : Chord n, valid e d=true ∧ f.Near e ∧ f.Near d ∧ f.tag e d=z

theorem buildPair {z : Key} (i u j v : ℤ) (a : |i|≤2 ∧ |u|≤2 ∧ i%2=u%2)
    (b : |j|≤2 ∧ |v|≤2 ∧ j%2=v%2) (d : i≠j ∨ u≠v) (h : key i u j v=z) :
    f.has z := by
  obtain ⟨x,lx,nx,ix,ux⟩ := f.realize i u a.1 a.2.1 a.2.2
  obtain ⟨y,ly,ny,iy,uy⟩ := f.realize j v b.1 b.2.1 b.2.2
  have ne : x≠y := by intro eq;subst x;omega
  exact ⟨x,y,(valid_iff ..).mpr ⟨lx,ly,ne⟩,nx,ny,by unfold tag;rw [ix,ux,iy,uy,h]⟩

theorem witnesses {r : Branch} (hr : r∈table) : f.has r.init ∧ f.has r.rival := by
  have a : f.has qe := f.buildPair 0 0 1 1 (by decide) (by decide) (by decide) (by decide)
  have b : f.has ee := f.buildPair 1 (-1) 1 1 (by decide) (by decide) (by decide) (by decide)
  have c : f.has qr := f.buildPair 0 0 2 0 (by decide) (by decide) (by decide) (by decide)
  have d : f.has me := f.buildPair (-1) (-1) 1 1 (by decide) (by decide) (by decide) (by decide)
  have e : f.has mv := f.buildPair (-1) (-1) 2 2 (by decide) (by decide) (by decide) (by decide)
  have g : f.has te := f.buildPair 0 (-2) 1 1 (by decide) (by decide) (by decide) (by decide)
  have h : f.has tv := f.buildPair 0 (-2) 2 2 (by decide) (by decide) (by decide) (by decide)
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact ⟨a,d⟩
  exact ⟨a,b⟩
  exact ⟨b,d⟩
  exact ⟨b,e⟩
  exact ⟨a,g⟩
  exact ⟨c,a⟩
  exact ⟨c,h⟩
end Frame
end PathLaw
