import VariableGap
set_option autoImplicit false
namespace Shortcuts.Spectrum

-- Multiplication by any odd integer changes the Pell norm from -1 to -t².
def Z (i : Nat) := (Pell.orbit (7,5) i).1.toNat
def W (i : Nat) := (Pell.orbit (7,5) i).2.toNat

theorem parameters (i : Nat) :
    5+2*i ≤ W i ∧ 4*W i ≤ 3*Z i ∧ Z i ≤ 2*W i ∧
    Z i % 2 = 1 ∧ W i % 2 = 1 ∧ Pell.norm (Z i) (W i) = -1 := by
  have hg := Pell.cone (s := (7,5)) (by decide) (by decide) (by decide) (by decide) i
  have ho := Pell.odd_orbit (7,5) (by decide) (by decide) i
  have hp := Pell.positive_orbit (7,5) (by decide) (by decide) i
  dsimp only at hg
  unfold Z W
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [Int.toNat_of_nonneg (Int.le_of_lt hp.1), Int.toNat_of_nonneg (Int.le_of_lt hp.2)]
  exact Pell.slow_norm i

theorem oddSquare (t : Nat) (ho : t % 2 = 1) : t*t=8*((t*t-1)/8)+1 := by
  have form : t%8=1 ∨ t%8=3 ∨ t%8=5 ∨ t%8=7 := by omega
  have e : (t*t)%8=1 := by
    rw [Nat.mul_mod]
    rcases form with e|e|e|e <;> rw [e] <;> decide
  omega

theorem dilate (z w t : Int) (eq : Pell.norm z w = -1) :
    Pell.norm (t*z) (t*w) = -(t*t) := by
  calc
    _ = t*t*Pell.norm z w := by
      unfold Pell.norm
      rw [Int.mul_sub, show t*z*(t*z)=t*t*(z*z) by ac_rfl,
          show 2*(t*w*(t*w))=t*t*(2*(w*w)) by ac_rfl]
    _ = _ := by rw [eq,Int.mul_neg,Int.mul_one]

def loss (t : Nat) := (t*t-1)/8
def bonus (z w t : Nat) := ((t*w+1)*(t*(z-w)))/4
def stations (z w t : Nat) := t*(z+w)+2

theorem scaled_aux {z w t : Nat}
    (ha : 4*w≤3*z) (hb : z≤2*w) (hz : z%2=1) (hw : w%2=1)
    (he : Pell.norm z w = -1) (ht : 3≤t) (ho : t%2=1)
    (room : 2000000*t≤w) :
    ∃ a b, FirstCertificate (stations z w t) a b (loss t) (bonus z w t) := by
  let l := (t*w-1)/2
  let m := (t*z+1)/2
  let n := stations z w t
  let d := loss t
  have ow : (t*w)%2=1 := by rw [Nat.mul_mod,ho,hw]
  have oz : (t*z)%2=1 := by rw [Nat.mul_mod,ho,hz]
  have el : t*w=2*l+1 := by dsimp [l];omega
  have em : t*z+1=2*m := by dsimp [m];omega
  have ed : t*t=8*d+1 := oddSquare _ ho
  have sq := Nat.mul_le_mul ht ht
  have hd : 1≤d := by omega
  have split : n=t*z+t*w+2 := by simp only [n,stations,Nat.mul_add]
  have hn : n=2*(l+m+1) := by omega
  have hh := Nat.mul_le_mul_left t ha
  have hi := Nat.mul_le_mul_left t hb
  have hr := Nat.mul_le_mul_left t room
  rw [show t*(4*w)=4*(t*w) by ac_rfl,show t*(3*z)=3*(t*z) by ac_rfl] at hh
  rw [show t*(2*w)=2*(t*w) by ac_rfl] at hi
  rw [show t*(2000000*t)=2000000*(t*t) by ac_rfl] at hr
  have ml : l+1≤m := by omega
  have hm : 3≤m := by omega
  have hc : n≤16*(min l m-2*d) := by omega
  have hwd : 2*d≤min l m-2*d := by omega
  have hj : (6000*n)*d < (l+1)*(m-l-1) := by
    have h := Nat.mul_le_mul (by omega : n≤8*(l+1)) (by omega : n≤32*(m-l-1))
    rw [show 8*(l+1)*(32*(m-l-1))=256*((l+1)*(m-l-1)) by
        change _=(8*32)*_;ac_rfl] at h
    have k := Nat.mul_lt_mul_of_pos_left (by omega : 1536000*d<n) (by omega : 0<n)
    rw [show n*(1536000*d)=256*(6000*n*d) by
       change n*((256*6000)*d)=_;ac_rfl] at k
    omega
  have dg : Pell.twiceGap l m=2*(d : Int) := by
    have hx := dilate z w t he
    have xl : (t : Int)*(w : Int)=2*(l : Int)+1 := by omega
    have xm : (t : Int)*(z : Int)=2*(m : Int)-1 := by omega
    rw [xl,xm,Pell.norm_gap] at hx
    omega
  have gap : chordGain (central l m hn) = chordGain (shorter l m hn)+d := by
    have x := pell_graph_gap l m (by omega)
    dsimp only at x
    rw [dg] at x
    have hhg (k : Nat) (hk : k=2*(l+m+1)) :
        chordGain (central l m hk) = chordGain (shorter l m hk)+d := by
      subst k
      omega
    exact hhg n hn
  have hb' : bonus z w t=(l+1)*(m-l-1) := by
    have u : t*(z-w)=2*(m-l-1) := by rw [Nat.mul_sub];omega
    unfold bonus
    rw [u,show t*w+1=2*(l+1) by omega,show 2*(l+1)*(2*(m-l-1))=4*((l+1)*(m-l-1)) by
      change _=(2*2)*_;ac_rfl]
    omega
  rw [hb']
  exact ⟨_,_,variable_certificate hn hm hc hd hwd hj ml dg gap⟩

theorem scaled (i t : Nat) (ht : 3≤t) (ho : t%2=1) (room : 2000000*t≤W i) :
    ∃ a b, FirstCertificate (stations (Z i) (W i) t) a b (loss t) (bonus (Z i) (W i) t) := by
  obtain ⟨_,ha,hb,hz,hw,he⟩ := parameters i
  exact scaled_aux ha hb hz hw he ht ho room

#print axioms scaled
end Shortcuts.Spectrum
