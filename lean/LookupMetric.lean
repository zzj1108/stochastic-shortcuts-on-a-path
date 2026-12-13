import PackedMargin
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Shortcuts.Cert

/-- Read one base-2^w digit, with station zero in the most significant position. -/
def digit (w n code i : Nat) := (code >>> (w*(n-1-i))) % (2^w)
theorem digit_pack (w n : Nat) (f : Nat → Nat) (i : Nat) (hi:i<n)
    (h : ∀ j,j<n → f j<2^w) : digit w n (pack w f n) i=f i := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack]
    by_cases last:i=n
    · subst i;simp only [Nat.succ_sub_one,Nat.sub_self,Nat.mul_zero,Nat.pow_zero,Nat.div_one]
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (h n (by omega))]
    · have le : i<n := by omega
      have smaller:=ih le (fun j hj=>h j (by omega))
      have e : w*(n+1-1-i)=w*(n-1-i)+w := by
        rw [show n+1-1-i=(n-1-i)+1 by omega,Nat.mul_add,Nat.mul_one]
      rw [e,Nat.pow_add,Nat.mul_comm (2^(w*(n-1-i))),←Nat.div_div_eq_div_mul,
        Nat.mul_add_div (Nat.pow_pos (by decide : 0<2)),Nat.div_eq_of_lt (h n (by omega)),Nat.add_zero]
      exact smaller

def squareCode (n pathCode O : Nat) (e : Raw) :=
  let via (a b : Nat) := vertical n (fun x=>path x a)+O+horizontal n (path b)
  pixelMin O pathCode (pixelMin O (via e.1 e.2) (via e.2 e.1))

theorem squareCode_ok {n P O : Nat} (hn:n≤60) (e : Raw) (ea:e.1<n) (eb:e.2<n)
    (hp:P=grid n path) (ho:O=grid n (fun _ _=>1)) :
    squareCode n P O e=grid n (oneMetric e) := by
  let A (x y : Nat) := path x e.1+1+path e.2 y
  let B (x y : Nat) := path x e.2+1+path e.1 y
  have eq (k j : Nat) : vertical n (fun x=>path x k)+O+horizontal n (path j) =
      grid n (fun x y=>path x k+1+path j y) := by rw [vertical_ok,horizontal_ok,ho,←grid_add,←grid_add]
  have bd (x y : Nat) (hx:x<n) (hy:y<n) : path x y≤n := by unfold path;omega
  have h (x y : Nat) (hx:x<n) (hy:y<n) : A x y<guardBit ∧ B x y<guardBit := by
    have a:=bd _ _ hx ea;have b:=bd _ _ eb hy;have c:=bd _ _ hx eb;have d:=bd _ _ ea hy
    dsimp [A,B,guardBit];omega
  dsimp only [squareCode]
  rw [eq,eq,pixelMin_ok n A B _ ho (fun x y hx hy=>(h _ _ hx hy).1) (fun x y hx hy=>(h _ _ hx hy).2),hp]
  exact pixelMin_ok n path _ _ ho (fun x y hx hy=>by have:=bd _ _ hx hy;change _<524288;omega)
    (fun x y hx hy=>Nat.lt_of_le_of_lt (Nat.min_le_left ..) (h _ _ hx hy).1)

theorem column_digit {n C : Nat} (e : Raw) (hn : n≤60) (eq : C=grid n (oneMetric e)) (i : Nat) (hi:i<n) :
    digit (width*n) n C i=column n e i := by
  have ps (x y : Nat) : path x y=path y x := Nat.add_comm ..
  have sym (x y : Nat) : oneMetric e x y=oneMetric e y x := by
    unfold oneMetric relax;rw [ps x y,ps x e.1,ps x e.2,ps e.1 y,ps e.2 y];omega
  rw [eq];unfold grid;rw [digit_pack _ _ _ _ hi]
  · exact pack_congr (fun j _=>sym i j)
  · intro j hj;apply pack_lt;intro k hk
    have cap : oneMetric e j k≤path j k := Nat.min_le_left .. 
    unfold path at cap;change _<1048576;omega
end Shortcuts.Cert
