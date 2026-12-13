import LookupMetric
import TableMethod
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Shortcuts.Cert

def assemble (n : Nat) (xs : List Nat) := pack (width*n) (fun i=>xs[i]?.getD 0) n
def cacheOK (n P O : Nat) (e : Raw) (xs : List Nat) : Bool :=
  decide (assemble n xs=squareCode n P O e) && xs.all (fun k=>decide (k<2^(width*n)))
theorem cache_correct {n P O : Nat} (e : Raw) (xs : List Nat) (hn : n≤60) (ea:e.1<n) (eb:e.2<n)
    (hp:P=grid n path) (ho:O=grid n (fun _ _=>1)) (ok:cacheOK n P O e xs=true) :
    ∀ i,i<n → xs[i]?.getD 0=column n e i := by
  simp only [cacheOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have cap (i : Nat) : xs[i]?.getD 0<2^(width*n) := by
    cases h:xs[i]? with
    | none => exact Nat.pow_pos (by decide)
    | some v => exact ok.2 _ (List.mem_of_getElem? h)
  intro i hi
  have z:=column_digit e hn ((ok.1).trans (squareCode_ok hn e ea eb hp ho)) i hi
  rw [assemble,digit_pack _ _ _ _ hi (fun j _=>cap j)] at z;exact z

def spread (n k : Nat) :=
  units width n*pack (width*n) (fun i=>digit width n k i) n
def cachedJoint (n W O tri : Nat) (cols : List Nat) (f : Raw) :=
  let fromA:=cols[f.1]?.getD 0
  let fromB:=cols[f.2]?.getD 0
  let rowRepeat:=units (width*n) n
  let forward:=spread n fromA+O+fromB*rowRepeat
  let backward:=spread n fromB+O+fromA*rowRepeat
  let d:=pixelMin O (assemble n cols) (pixelMin O forward backward)
  W-(d &&& tri)%(base-1)

theorem cachedJoint_eq {n W P O tri : Nat} (e f : Raw) (xs : List Nat) (hn:n≤60)
    (ea:e.1<n) (eb:e.2<n) (fa:f.1<n) (fb:f.2<n)
    (hp:P=grid n path) (ho:O=grid n (fun _ _=>1)) (ht:tri=grid n (fun x y=>if x<y then base-1 else 0))
    (ok:cacheOK n P O e xs=true) :
    cachedJoint n W O tri xs f=jointPacked (metric n e) W f := by
  have vals:=cache_correct e xs hn ea eb hp ho ok
  have ass : assemble n xs=grid n (oneMetric e) := by
    have z:=ok;simp only [cacheOK,Bool.and_eq_true,decide_eq_true_eq] at z
    exact z.1.trans (squareCode_ok hn e ea eb hp ho)
  have same (i x : Nat) : oneMetric e x i=oneMetric e i x := by
    have ps (x y : Nat) : path x y=path y x := Nat.add_comm ..
    unfold oneMetric relax;rw [ps x i,ps x e.1,ps x e.2,ps e.1 i,ps e.2 i];omega
  have spre (i : Nat) (hi:i<n) : spread n (column n e i)=(metric n e).toColumn i := by
    unfold spread;congr 1;apply pack_congr;intro x hx;unfold column
    apply digit_pack _ _ _ _ hx;intro j hj
    have h : oneMetric e j i≤path j i := Nat.min_le_left ..;unfold path at h;change _<1048576;omega
  have hor (i : Nat) : column n e i*units (width*n) n=(metric n e).fromRow i := by
    change pack width _ n*_ =pack width _ n*_;congr 1;apply pack_congr;intro x _;exact same i x
  have ones : O=(metric n e).ones := ho.trans (horizontal_ok n (fun _=>1)).symm
  dsimp only [cachedJoint];rw [vals _ fa,vals _ fb,spre _ fa,spre _ fb,hor,hor,ass,ones,ht];rfl

theorem check_from_cache (a : Sample) (z : Entry) (xs : List Nat) (entries : List Entry)
    (hn : a.n≤60) (ea:z.1.1<a.n) (eb:z.1.2<a.n)
    (fy : ∀ f∈entries,f.1.1<a.n ∧ f.1.2<a.n)
    (P O tri : Nat) (hp:P=grid a.n path) (ho:O=grid a.n (fun _ _=>1))
    (ht:tri=grid a.n (fun x y=>if x<y then base-1 else 0))
    (ok:cacheOK a.n P O z.1 xs=true)
    (check: entries.all (fun f=>a.pairCheck z f (fun i=>xs[i]?.getD 0) (cachedJoint a.n a.W O tri xs))=true) :
    a.check z entries=true := by
  apply List.all_eq_true.mpr;intro f hf
  have ⟨fa,fb⟩:=fy f hf
  have cert:=List.all_eq_true.mp check f hf
  dsimp only [Sample.pairCheck] at cert ⊢
  rw [cache_correct z.1 xs hn ea eb hp ho ok _ fa,cache_correct z.1 xs hn ea eb hp ho ok _ fb,
      cachedJoint_eq z.1 f.1 xs hn ea eb fa fb hp ho ht ok] at cert
  exact cert
end Shortcuts.Cert
