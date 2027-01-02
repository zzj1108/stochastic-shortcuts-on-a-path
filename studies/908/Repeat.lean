import P904
set_option maxHeartbeats 3500000
namespace Repeat908
open S904

-- A row with no cycle longer than three has to pay for transpositions.
def ev (u : Triple) := if (u.f+u.laps.length)%2=0 then 1 else 0
def top (u : Triple) := match u.laps with
  | [] => 2
  | a::_ => a.k
def out (u : Triple) := if ev u=1 then 56-top u else 0
def long (u : Triple) := if ev u=1 then top u-4 else 0

theorem equalThree (xs : List Lap) (h : ∀ y ∈ xs, y.k≤3) :
    rest xs=3*xs.length := by
  induction xs with
  | nil => simp [rest,total]
  | cons x l ih =>
    have := h x (by simp)
    have := x.size
    have := ih (fun t ht => h t (by simp [ht]))
    simp only [rest,total,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem perRow (u : Triple) : 2*out u+2*long u≤104*ev u+u.f ∧
    out u≤54*ev u ∧ 3*ev u≤out u+u.f := by
  have w := u.size
  by_cases h : ev u=1
  · unfold out long
    rw [h,if_pos rfl,if_pos rfl]
    have p : (u.f+u.laps.length)%2=0 := by unfold ev at h; split at h <;> omega
    unfold top
    cases t : u.laps with
    | nil =>
      rw [t] at w
      simp [rest,total] at w
      simp only
      omega
    | cons x l =>
      rw [t] at w p
      have := x.size
      have z : x.k=3 → 2≤u.f := by
        intro j
        have := equalThree l (fun y m => Nat.le_trans (u.ordered x l t y m) (by omega))
        simp only [List.length_cons,rest,total,List.map_cons,List.sum_cons] at w p this
        omega
      cases l with
      | nil =>
        simp only [List.length_cons,List.length_nil,rest,total,List.map_cons,
          List.map_nil,List.sum_cons,List.sum_nil] at w p
        simp only
        omega
      | cons y r =>
        have := y.size
        simp only [rest,total,List.map_cons,List.sum_cons] at w
        simp only
        omega
  · have e : ev u=0 := by unfold ev at h ⊢; split <;> simp_all
    simp [out,long,e]

theorem sumRows (l : List Triple) :
    2*total l out+2*total l long≤104*total l ev+total l Triple.f ∧
    total l out≤54*total l ev ∧ 3*total l ev≤total l out+total l Triple.f := by
  induction l with
  | nil => simp [total]
  | cons u l ih =>
    have := perRow u
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

-- Counts on a table, measured by the number of odd rows.
def gap (x : Nat) := 56*x-(x*x+55*(x%2))
theorem identity (x : Nat) (h : x≤55) :
    x*x+55*(x%2)+gap x=56*x := by
  have z : ∀ a : Fin 56, a.val*a.val+55*(a.val%2)≤56*a.val := by decide +kernel
  have : x*x+55*(x%2)≤56*x := z ⟨x,by omega⟩
  unfold gap
  omega

theorem tableSum (l : List Nat) (h : ∀ i ∈ l, i≤55) :
    total l (fun x => x*x)+55*total l (fun x => x%2)+total l gap=56*l.sum := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    have := identity i (h i (by simp))
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem witnesses (l : List Nat) (h : ∀ n ∈ l, n%2=1) :
    l.sum=l.length+2*total l (fun n => n/2) := by
  induction l with
  | nil => simp [total]
  | cons n l ih =>
    have := h n (by simp)
    have := ih (fun t ht => h t (by simp [ht]))
    simp only [total,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

structure Reading (c : Census) where
  odd : List Nat
  size : odd.length=5187000
  limit : ∀ i ∈ odd, i≤55
  incidences : odd.sum=3*c.O
  agree : total c.us ev+c.O=95095000
  tetra : Nat
  second : total odd (fun x => x*x)=57*c.O+8*tetra
  hits : List Nat
  length : hits.length=5187000
  parity : ∀ n ∈ hits, n%2=1
  paths : hits.sum+3305*total odd (fun x => x%2)=3305*5187000

variable {c : Census}
def R (v : Reading c) := total v.hits (fun n => n/2)
def H (v : Reading c) := 8568924000-R v
def G (v : Reading c) := total v.odd gap+8*v.tetra

theorem recovery (v : Reading c) :
    R v≤8568924000 ∧ 2*H v=3305*total v.odd (fun x => x%2) ∧
    3305*111*c.O=110*H v+3305*G v := by
  have a := witnesses v.hits v.parity
  have b := tableSum v.odd v.limit
  rw [v.length] at a
  rw [v.second,v.incidences] at b
  have := v.paths
  unfold H R G
  omega

theorem upper (v : Reading c) :
    366855*(total c.us out+total c.us long)+52*(110*H v+3305*G v)
      ≤366855*(4944940000+5*c.P) ∧ total c.us out≤5135130000 := by
  have := recovery v
  have := sumRows c.us
  have := v.agree
  have := c.roots
  omega

theorem withoutP (v : Reading c) (p : c.P=0) :
    3*total c.us ev≤total c.us out ∧
    366855*(total c.us out+total c.us long)+5720*H v+171860*G v
    ≤366855*4944940000 := by
  have := upper v
  have := sumRows c.us
  have := c.roots
  omega

end Repeat908

#print axioms Repeat908.equalThree
#print axioms Repeat908.perRow
#print axioms Repeat908.sumRows
#print axioms Repeat908.identity
#print axioms Repeat908.tableSum
#print axioms Repeat908.witnesses
#print axioms Repeat908.recovery
#print axioms Repeat908.upper
#print axioms Repeat908.withoutP
