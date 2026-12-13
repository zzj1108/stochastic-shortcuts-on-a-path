import Lane
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Shortcuts.Cert

def units (w n : Nat) := pack w (fun _=>1) n
def horizontal (n : Nat) (f : Nat → Nat) := pack width f n*units (width*n) n
def vertical (n : Nat) (f : Nat → Nat) := units width n*pack (width*n) f n
theorem horizontal_ok (n : Nat) (f : Nat → Nat) : horizontal n f=grid n (fun _ y=>f y) := by
  unfold horizontal grid units;rw [←pack_scale];simp
theorem vertical_ok (n : Nat) (f : Nat → Nat) : vertical n f=grid n (fun x _=>f x) := by
  have eq (c : Nat) : pack width (fun _=>c) n=units width n*c := by
    rw [Nat.mul_comm];unfold units;rw [←pack_scale];simp
  unfold vertical grid
  simp only [eq,pack_scale]

private theorem sumMod (n m : Nat) (f g : Nat → Nat) (h : ∀ i,i<n → f i%m=g i%m) :
    prefixSum n f%m=prefixSum n g%m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixSum];rw [Nat.add_mod,Nat.add_mod (prefixSum n g),ih (fun i hi=>h i (by omega)),h n (by omega)]
theorem grid_mod (n : Nat) (f : Nat → Nat → Nat) :
    grid n f%(base-1)=prefixSum n (fun x=>prefixSum n (f x))%(base-1) := by
  have eq (k : Nat) : 2^(width*k)%(base-1)=1%(base-1) := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih];decide +revert
  unfold grid
  rw [pack_mod _ _ _ _ (eq n)]
  exact sumMod _ _ _ _ (fun i _=>pack_mod _ _ _ _ (by decide))

/-- Precomputed distances in the graph with the first chord, plus shared masks. -/
structure PackedMetric where
  ones : Nat
  triangle : Nat
  distances : Nat
  toColumn : Nat → Nat
  fromRow : Nat → Nat

def metric (n : Nat) (e : Raw) : PackedMetric :=
  let d:=relax path e.1 e.2
  ⟨units width n*units (width*n) n,
    grid n (fun x y=>if x<y then base-1 else 0),
    grid n d,fun i=>vertical n (fun x=>d x i),fun i=>horizontal n (fun y=>d i y)⟩

def jointPacked (p : PackedMetric) (W : Nat) (f : Raw) : Nat :=
  let forward:=p.toColumn f.1+p.ones+p.fromRow f.2
  let backward:=p.toColumn f.2+p.ones+p.fromRow f.1
  let bothD:=pixelMin p.ones p.distances (pixelMin p.ones forward backward)
  W-(bothD &&& p.triangle)%(base-1)

private theorem prefixBound (n c : Nat) (f : Nat → Nat) (h : ∀ i,i<n → f i≤c) : prefixSum n f≤n*c := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    have t:=ih (fun i hi=>h i (by omega));have z:=h n (by omega)
    simp only [prefixSum,Nat.succ_mul];omega
theorem jointPacked_ok {n W : Nat} (e f : Raw) (hn : n≤60) (f1 : f.1<n) (f2 : f.2<n) :
    jointPacked (metric n e) W f=rawJoint n W e f := by
  let d:=relax path e.1 e.2
  let A (x y : Nat) := d x f.1+1+d f.2 y
  let B (x y : Nat) := d x f.2+1+d f.1 y
  let m:=metric n e
  have o : m.ones=grid n (fun _ _=>1) := horizontal_ok n (fun _=>1)
  have bound (x y : Nat) (hx : x<n) (hy : y<n) : d x y≤n := by
    have b : d x y≤path x y := Nat.min_le_left _ _
    unfold path at b;omega
  have via (i j : Nat) :
      m.toColumn i+m.ones+m.fromRow j=grid n (fun x y=>d x i+1+d j y) := by
    change vertical n (fun x=>d x i)+m.ones+horizontal n (fun y=>d j y)=_
    rw [vertical_ok,o,horizontal_ok,←grid_add,←grid_add]
  have ab (x y : Nat) (hx : x<n) (hy : y<n) : A x y<guardBit ∧ B x y<guardBit := by
    have a:=bound x f.1 hx f1;have b:=bound x f.2 hx f2
    have c:=bound f.1 y f1 hy;have v:=bound f.2 y f2 hy
    dsimp [A,B,guardBit];omega
  unfold jointPacked
  change W-((pixelMin m.ones (grid n d) (pixelMin m.ones _ _)) &&& m.triangle)%(base-1)=_
  rw [via f.1 f.2,via f.2 f.1,pixelMin_ok n A B _ o (fun x y hx hy=>(ab x y hx hy).1) (fun x y hx hy=>(ab x y hx hy).2)]
  rw [pixelMin_ok n d _ _ o (fun x y hx hy=>by have:=bound x y hx hy;dsimp [guardBit];omega)
    (fun x y hx hy=>Nat.lt_of_le_of_lt (Nat.min_le_left ..) (ab x y hx hy).1)]
  let both:=relax d f.1 f.2
  let F (x y : Nat) := if x<y then both x y else 0
  change W-(grid n both &&& grid n (fun x y=>if x<y then base-1 else 0))%(base-1)=_
  have db (x y : Nat) (hx : x<n) (hy : y<n) : both x y≤n := Nat.le_trans (Nat.min_le_left ..) (bound x y hx hy)
  rw [grid_and n both _ (fun x y hx hy=>by have:=db x y hx hy;dsimp [base];omega)
    (fun x y _ _=>by split <;> decide)]
  have eq : grid n (fun x y=>both x y &&& (if x<y then base-1 else 0))=grid n F := by
    apply grid_ext;intro x y hx hy;by_cases h : x<y <;> simp only [h,F,if_true,if_false,Nat.and_zero]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n:=20) (by have:=db x y hx hy;change _<1048576;omega)
  rw [eq,grid_mod]
  have row (x : Nat) (hx : x<n) : prefixSum n (F x)≤n*n := by
    apply prefixBound;intro y hy;unfold F;split
    · exact db _ _ hx hy
    · omega
  have h:=prefixBound n (n*n) _ row
  have cap:=Nat.mul_le_mul hn (Nat.mul_le_mul hn hn)
  rw [Nat.mod_eq_of_lt (by change _<1048575;omega : prefixSum n (fun x=>prefixSum n (F x))<base-1)]
  rfl
end Shortcuts.Cert
