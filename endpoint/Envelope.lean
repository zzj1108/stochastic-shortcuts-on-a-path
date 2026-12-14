import FastThreshold
import Potential
set_option autoImplicit false
namespace Shortcuts

def Feasible (n : Nat) (a : Profile) := ∃ e f : Chord n, valid e f=true ∧ profile e f=a
structure Initial (n : Nat) (a : Profile) : Prop where
  attained : Feasible n a
  top : ∀ z, Feasible n z → z.solo≤a.solo
  tie : ∀ z, Feasible n z → z.solo=a.solo → z.joint≤a.joint

private theorem finiteTop {α : Type} (R : α → α → Prop) (P : α → Prop)
    (cmp : ∀ a b, R a b ∨ R b a) (tr : ∀ a b c, R a b → R b c → R a c)
    (xs : List α) (nonempty : ∃ a, a∈xs ∧ P a) :
    ∃ a, a∈xs ∧ P a ∧ ∀ x, x∈xs → P x → R x a := by
  classical
  induction xs with
  | nil => simp at nonempty
  | cons a xs ih =>
    by_cases tail : ∃ x, x∈xs ∧ P x
    · obtain ⟨b,mem,pb,top⟩ := ih tail
      by_cases pa : P a
      · rcases cmp a b with ab|ba
        · refine ⟨b,List.mem_cons_of_mem _ mem,pb,?_⟩
          intro x m p;rcases List.mem_cons.mp m with rfl|m
          · exact ab
          · exact top _ m p
        · refine ⟨a,List.mem_cons_self,pa,?_⟩
          intro x m p;rcases List.mem_cons.mp m with rfl|m
          · exact (cmp _ _).elim id id
          · exact tr _ _ _ (top _ m p) ba
      · refine ⟨b,List.mem_cons_of_mem _ mem,pb,?_⟩
        intro x m p;rcases List.mem_cons.mp m with rfl|m
        · contradiction
        · exact top _ m p
    · obtain ⟨w,m,p⟩ := nonempty
      rcases List.mem_cons.mp m with rfl|m
      · refine ⟨w,List.mem_cons_self,p,?_⟩
        intro x mx px;rcases List.mem_cons.mp mx with rfl|mx
        · exact (cmp _ _).elim id id
        · exact False.elim (tail ⟨_,mx,px⟩)
      · exact False.elim (tail ⟨_,m,p⟩)

private def edges (n : Nat) : List (Chord n) := (List.finRange n).flatMap fun x => (List.finRange n).map (x,·)
private theorem finMem {n : Nat} (x : Fin n) : x∈List.finRange n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    rw [List.finRange_succ]
    refine Fin.cases (by simp) (fun y => ?_) x
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y,ih y,rfl⟩)
private theorem edgeMem {n : Nat} (e : Chord n) : e∈edges n := by
  rcases e with ⟨x,y⟩
  simp [edges,finMem]
private def profiles (n : Nat) := (edges n).flatMap fun e => (edges n).map (profile e)
private theorem pmem {n : Nat} {z : Profile} (h : Feasible n z) : z∈profiles n := by
  obtain ⟨e,f,_,rfl⟩ := h
  exact List.mem_flatMap.mpr ⟨e,edgeMem e,List.mem_map.mpr ⟨f,edgeMem f,rfl⟩⟩

theorem choose_start (n : Nat) (hn : 4≤n) : (∃ q : Chord n,bestSingle q) ∧ ∃ a, Initial n a := by
  let e : Chord n := (⟨0,by omega⟩,⟨2,by omega⟩)
  let f : Chord n := (⟨0,by omega⟩,⟨3,by omega⟩)
  have v : valid e f=true := (valid_iff ..).mpr ⟨by change 0+1<2;decide,by change 0+1<3;decide,by
    intro h; have bad := congrArg (fun c : Chord n => c.2.val) h
    change 2=3 at bad;omega⟩
  have fe : Feasible n (profile e f) := ⟨e,f,v,rfl⟩
  constructor
  · obtain ⟨q,_,hq,top⟩ := finiteTop (fun x y : Chord n => chordGain x≤chordGain y) legalSingle
      (fun _ _ => Nat.le_total ..) (fun _ _ _ => Nat.le_trans) (edges n) ⟨e,edgeMem e, (valid_iff .. |>.mp v).1⟩
    exact ⟨q,hq,fun x hx=>top x (edgeMem x) hx⟩
  · let R (x y : Profile) := x.solo<y.solo ∨ (x.solo=y.solo ∧ x.joint≤y.joint)
    obtain ⟨a,_,pa,top⟩ := finiteTop R (Feasible n)
      (fun x y => by unfold R;omega) (fun x y z => by unfold R;omega) (profiles n) ⟨_,pmem fe,fe⟩
    exact ⟨a,pa,fun x p=>by have h := top x (pmem p) p;unfold R at h;omega,
      fun x p eq=>by have h := top x (pmem p) p;unfold R at h;omega⟩

-- Smallest exact ratio among all profiles with higher joint benefit.
theorem first_exists {n : Nat} {a : Profile} (ha : Initial n a)
    (witness : ∃ z, Feasible n z ∧ a.joint<z.joint) :
    ∃ b L H, FirstCertificate n a b L H := by
  let L (z : Profile) := a.solo-z.solo
  let H (z : Profile) := z.joint-a.joint
  let P (z : Profile) := Feasible n z ∧ a.joint<z.joint
  let R (x y : Profile) := if H x=0 then True else if H y=0 then False else L y*H x≤L x*H y
  have cmp (x y : Profile) : R x y ∨ R y x := by
    unfold R;by_cases hx : H x=0 <;> by_cases hy : H y=0 <;> simp [hx,hy] <;> omega
  have tr (x y z : Profile) (h : R x y) (g : R y z) : R x z := by
    by_cases hx : H x=0 <;> by_cases hy : H y=0 <;> by_cases hz : H z=0 <;> simp_all [R]
    have u := Nat.mul_le_mul_right (H x) g
    have v := Nat.mul_le_mul_right (H z) h
    have cancel : H y*(L z*H x) ≤ H y*(L x*H z) := calc
      H y*(L z*H x) = (L z*H y)*H x := by ac_rfl
      _ ≤ (L y*H z)*H x := u
      _ = (L y*H x)*H z := by ac_rfl
      _ ≤ (L x*H y)*H z := v
      _ = H y*(L x*H z) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left cancel (by omega)
  obtain ⟨w,fw,jw⟩ := witness
  obtain ⟨b,_,pb,top⟩ := finiteTop R P cmp tr (profiles n) ⟨w,pmem fw,fw,jw⟩
  obtain ⟨fb,jb⟩ := pb
  have sb := ha.top b fb
  have strict : b.solo<a.solo := by have h := ha.tie b fb;omega
  have pl : 0<L b := by dsimp [L];omega
  have ph : 0<H b := by dsimp [H];omega
  refine ⟨b,L b,H b,⟨pl,ph⟩,ha.attained,fb,by dsimp [L];omega,by dsimp [H];omega,?_⟩
  intro e f legal
  let z := profile e f
  have fz : Feasible n z := ⟨e,f,legal,rfl⟩
  have sz := ha.top _ fz
  refine ⟨sz,?_⟩
  by_cases j : a.joint<z.joint
  · have jj : H z≠0 := by dsimp [H];omega
    have bb : H b≠0 := by omega
    have best := top z (pmem fz) ⟨fz,j⟩
    simp only [R,if_neg jj,if_neg bb] at best
    apply (crossover a z (L z) (H z) (L b) (H b) (by dsimp [L];omega) (by dsimp [H];omega)).2.mpr
    simpa only [Nat.mul_comm (L z) (H b)] using best
  · exact boundScore z a _ _ sz (by omega)

#print axioms choose_start
#print axioms first_exists
end Shortcuts

