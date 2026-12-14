import TreeProof
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000
namespace Packed
open Finset Fast Shortcuts
variable {e f g : Edge} {a b : Mat}

def legal (e f g : Edge) :=
  ok 40 e ∧ ok 40 f ∧ ok 40 g ∧ e≠f ∧ e≠g ∧ f≠g
def feasible (v : P) := ∃ e f g, legal e f g ∧ score 40 e f g=v

def rev (i : ℕ) := 39-i
def flip (e : Edge) : Edge := (rev e.2,rev e.1)
theorem back (u : ok 40 e) : flip (flip e)=e := by
  unfold ok at u
  apply Prod.ext <;> simp only [flip,rev] <;> omega
theorem good (u : ok 40 e) : ok 40 (flip e) := by
  unfold ok at *;simp only [flip,rev];omega
theorem invert (u : ok 40 e) : rank (key (flip e))+rank (key e)=18 := by
  have h (p : Edge) (v : ok 40 p) : rank (key p)=p.1/4+p.2/4 := by
    unfold ok at v;unfold rank key
    rw [show (10*(p.1/4)+p.2/4)/10=p.1/4 by omega,
      show (10*(p.1/4)+p.2/4)%10=p.2/4 by omega]
  rw [h e u,h _ (good u)]
  unfold ok at u;simp only [flip,rev];omega

def reflects (a b : Mat) := ∀ i j, i<40 → j<40 → a (rev i) (rev j)=b i j
theorem firstMirror : reflects (initD 40) (initD 40) := by
  intro i j h k;unfold initD rev;split <;> split <;> omega
theorem nextMirror (h : reflects a b) (u : ok 40 e) :
    reflects (update a (flip e)) (update b e) := by
  intro i j x y
  have r : e.1<40 := by unfold ok at u;omega
  simp only [update,flip,h i j x y,h i e.2 x u.2,h i e.1 x r,h e.2 j u.2 y,h e.1 j r y]
  rw [min_comm (_+1+_) (_+1+_)]

theorem reversedSum (s : ℕ → ℕ) :
    ∑ i∈range 40, s (rev i) = ∑ i∈range 40, s i := by
  refine sum_bij (fun i _=>rev i) ?_ ?_ ?_ (fun _ _=>rfl)
  · intro i _;simp [rev];omega
  · intro i hi j hj eq
    rw [mem_range] at hi hj;change rev i=rev j at eq;unfold rev at eq;omega
  · intro i hi
    rw [mem_range] at hi;exact ⟨rev i,mem_range.mpr (by unfold rev;omega),by change rev (rev i)=i;unfold rev;omega⟩

theorem mirrorGain (x : MetricTable 40 a) (y : MetricTable 40 b) (h : reflects a b) :
    saving 40 a=saving 40 b := by
  have eq : total b=total a := by
    calc
      _ = ∑ i∈range 40, ∑ j∈range 40, a (rev i) (rev j) :=
        sum_congr rfl fun i hi => sum_congr rfl fun j hj=>(h i j (mem_range.mp hi) (mem_range.mp hj)).symm
      _ = ∑ i∈range 40, ∑ j∈range 40, a (rev i) j :=
        sum_congr rfl fun i _=>reversedSum (a (rev i))
      _ = _ := reversedSum (fun i=>∑ j∈range 40, a i j)
  rw [x.sum,y.sum] at eq
  unfold saving;omega

theorem mirrorScore (u : ok 40 e) (v : ok 40 f) (w : ok 40 g) :
    score 40 (flip e) (flip f) (flip g)=score 40 e f g := by
  have m := first 40
  have x := nextMirror firstMirror u
  have y := nextMirror firstMirror v
  have z := nextMirror firstMirror w
  have r := nextMirror x v
  unfold score;dsimp only
  rw [mirrorGain (m.next _) (m.next _) x,mirrorGain (m.next _) (m.next _) y,
    mirrorGain (m.next _) (m.next _) z,
    mirrorGain ((m.next _).next _) ((m.next _).next _) r,
    mirrorGain ((m.next _).next _) ((m.next _).next _) (nextMirror x w),
    mirrorGain ((m.next _).next _) ((m.next _).next _) (nextMirror y w),
    mirrorGain (((m.next _).next _).next _) (((m.next _).next _).next _) (nextMirror r w)]

attribute [local irreducible] cost saving

theorem sameSaving {s t : List Edge} (us : ∀ x∈s, ok 40 x) (ut : ∀ x∈t, ok 40 x)
    (eq : relation 40 s=relation 40 t) : saving 40 (table 40 s)=saving 40 (table 40 t) := by
  have p := graph_exact 40 s us
  have q := graph_exact 40 t ut
  unfold saving
  apply congrArg (fun c=>cost (initD 40)-c)
  unfold cost
  apply sum_congr rfl;intro i hi
  apply sum_congr rfl;intro j hj
  have a := p.shortest ⟨i,mem_range.mp hi⟩ ⟨j,mem_range.mp hj⟩
  have b := q.shortest ⟨i,mem_range.mp hi⟩ ⟨j,mem_range.mp hj⟩
  have A := a.1
  have B := b.1
  rw [eq] at A
  rw [← eq] at B
  have z : table 40 s i j=table 40 t i j := Nat.le_antisymm (a.2 _ B) (b.2 _ A)
  exact congrArg (fun n=>if i<j then n else 0) z

theorem swap2 (u : ok 40 e) (v : ok 40 f) :
    saving 40 (table 40 [f,e])=saving 40 (table 40 [e,f]) := by
  apply sameSaving (by simp [u,v]) (by simp [u,v])
  funext i j;apply propext;simp only [relation,or_assoc,or_left_comm,or_comm]

theorem swapLeft (u : ok 40 e) (v : ok 40 f) (w : ok 40 g) :
    score 40 e f g=score 40 f e g := by
  have r : saving 40 (table 40 [g,f,e])=saving 40 (table 40 [g,e,f]) := by
    apply sameSaving (by simp [u,v,w]) (by simp [u,v,w])
    funext i j;apply propext;simp only [relation,or_assoc,or_left_comm,or_comm]
  have p := swap2 u v
  simp only [table] at r p
  simp only [score,p,r,P.mk.injEq,add_assoc,add_comm,add_left_comm,and_self]

theorem swapRight (u : ok 40 e) (v : ok 40 f) (w : ok 40 g) :
    score 40 e f g=score 40 e g f := by
  have r : saving 40 (table 40 [g,f,e])=saving 40 (table 40 [f,g,e]) := by
    apply sameSaving (by simp [u,v,w]) (by simp [u,v,w])
    funext i j;apply propext;simp only [relation,or_assoc,or_left_comm,or_comm]
  have p := swap2 v w
  simp only [table] at r p
  simp only [score,p,r,P.mk.injEq,add_assoc,add_comm,add_left_comm,and_self]

#print axioms mirrorScore
#print axioms swapLeft
#print axioms swapRight
end Packed
