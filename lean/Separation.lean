import FastLimit
set_option autoImplicit false
namespace Shortcuts
def fastN (i : Nat) := let s:=Pell.orbit (21,15) i;2*((Pell.leftTail s).toNat+(Pell.halfSpan s).toNat+1)
def slowN (i : Nat) := let s:=Pell.orbit (7,5) i;2*((Pell.leftTail s).toNat+(Pell.halfSpan s).toNat+1)
theorem orbit_size_index (seed : Int × Int) (hs : seed=(7,5) ∨ seed=(21,15)) (i : Nat) :
    let s:=Pell.orbit seed i
    i<2*((Pell.leftTail s).toNat+(Pell.halfSpan s).toNat+1) := by
  have p : 0<seed.1 ∧ 0<seed.2 ∧ 4*seed.2≤3*seed.1 ∧ seed.1≤2*seed.2 := by rcases hs with rfl|rfl <;> decide
  have c:=(Pell.cone p.1 p.2.1 p.2.2.1 p.2.2.2 i).2.2
  dsimp only [Pell.leftTail];omega

-- At arbitrarily large station counts the first probability is smaller than
-- 1/(K n^(3/2)), and at others larger than K/n^(3/2).
theorem separated_scales (K N : Nat) :
    (∃ n a b L H, N≤n ∧ FirstCertificate n a b L H ∧
      K*K*(n*n*n)*(L*L)<(L+H)*(L+H)) ∧
    (∃ n a b L H, N≤n ∧ FirstCertificate n a b L H ∧
      K*K*((L+H)*(L+H))<(n*n*n)*(L*L)) := by
  constructor
  · let i:=200000+N+(256*K)*(256*K)
    let z:=Pell.orbit (21,15) i;let l:=(Pell.leftTail z).toNat;let m:=(Pell.halfSpan z).toNat
    let n:=fastN i;let J:=(l+1)*(m-l-1);let D:=1+J
    have idx:=orbit_size_index (21,15) (Or.inr rfl) i
    change i<n at idx
    have hi : 200000≤i := by dsimp [i];omega
    have cert:=fast_orbit_first i hi
    have cap: n*n≤256*D := (fast_scale i hi).2
    have low : (256*K)*(256*K)<n := by dsimp [i] at idx;omega
    have pos : 0<n := by omega
    have n3:=Nat.mul_pos (Nat.mul_pos pos pos) pos
    have left:=Nat.mul_lt_mul_of_pos_right low n3
    have right:=Nat.mul_le_mul cap cap
    rw [show (256*K)*(256*K)*(n*n*n)=(256*256)*(K*K*(n*n*n)) by ac_rfl,
        show n*(n*n*n)=(n*n)*(n*n) by ac_rfl] at left
    rw [show (256*D)*(256*D)=(256*256)*(D*D) by ac_rfl] at right
    have cmp : K*K*(n*n*n)<D*D := by
      have h:=Nat.lt_of_lt_of_le left right
      exact Nat.lt_of_mul_lt_mul_left h
    refine ⟨n,_,_,1,J,by dsimp [i] at idx;omega,cert,?_⟩
    simpa only [Nat.one_mul,Nat.mul_one] using cmp
  · let i:=sizeCut+N+(6001*K)*(6001*K)
    let n:=slowN i
    have idx:=orbit_size_index (7,5) (Or.inl rfl) i
    change i<n at idx
    have low : (6001*K)*(6001*K)<n := by dsimp [i] at idx;omega
    have cut : sizeCut≤i := by dsimp [i];omega
    obtain ⟨b,L,H,c,rate,_⟩:=slow_orbit_first i cut
    change H≤(6000*n)*L at rate
    have pos : 0<n := by omega
    have pl:=c.positive.1
    have k1 : L≤n*L := by simpa using Nat.mul_le_mul_right L (by omega : 1≤n)
    have eq : 6001*(n*L)=6000*n*L+n*L := by
      rw [show 6001=6000+1 by decide,Nat.add_mul,Nat.one_mul];ac_rfl
    have bd : L+H≤6001*(n*L) := by omega
    have u:=Nat.mul_le_mul_left (K*K) (Nat.mul_le_mul bd bd)
    have v:=Nat.mul_lt_mul_of_pos_right low (Nat.mul_pos (Nat.mul_pos pos pos) (Nat.mul_pos pl pl))
    rw [show K*K*(6001*(n*L)*(6001*(n*L)))=(6001*K)*(6001*K)*((n*n)*(L*L)) by ac_rfl] at u
    rw [show n*(n*n*(L*L))=(n*n*n)*(L*L) by ac_rfl] at v
    exact ⟨n,_,_,L,H,by dsimp [i] at idx;omega,c,Nat.lt_of_le_of_lt u v⟩

-- Numerators for the four independent availability outcomes. Comparison of
-- expected gains for positive 'on' is exactly comparison of the profile score.
theorem independent_objective {n : Nat} (e f : Chord n) (on off : Nat) :
    (off*off)*0+(on*off)*chordGain e+(off*on)*chordGain f+(on*on)*(profile e f).joint =
    on*score (profile e f) on off := by
  simp only [Nat.mul_zero,Nat.zero_add,score,singles,Nat.mul_add]
  ac_rfl
#print axioms separated_scales
#print axioms independent_objective
end Shortcuts

