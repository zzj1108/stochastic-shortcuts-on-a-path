import LawMixture
import LawOffsets
import BoundedPair
import GainRemainder
import RoutePoint
import RealEnvelope
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace PathLaw
open Shortcuts
def rad : ℕ := radius+200
def cutoff := sizeCut+1000*(rad+1)
def size (o : Bool) (i : ℕ) := 2*i + o.toNat
def center (n : ℝ) := (2-R)*n+(R-1)
structure Frame (n : ℕ) (t : ℝ) where
  l : ℕ
  k : ℕ
  s : ℤ
  sign : s=1 ∨ s= -1
  form : n=2*l+k+1
  middle : (k:ℝ)=center n-s*t/2
  limits : 0≤t ∧ t≤2
  big : cutoff≤n
variable {n : ℕ} {t : ℝ}

theorem makeFrame (o : Bool) (i : ℕ) (hn : cutoff≤size o i) :
    Nonempty (Frame (size o i) (phase (shift o) i)) := by
  let N := size o i
  let w := shift o + i*stepSize
  let x := phase (shift o) i
  have h : 100≤(N:ℝ) := by exact_mod_cast (show 100≤N by unfold cutoff at hn;unfold N;omega)
  have b : 1≤R ∧ R≤3/2 := ⟨by linarith [rb.1],rb.2.le⟩
  have ww : 2*w=(R-1)*((N:ℝ)-1)-1 := by
    cases o <;> simp [w,N,shift,stepSize,size] <;> ring
  have u := mul_le_mul_of_nonneg_right b.2 (by linarith : 0≤(N:ℝ)-1)
  have v := mul_le_mul_of_nonneg_right rb.1.le (by linarith : 0≤(N:ℝ)-1)
  have wh : 1≤w ∧ 2*w+4≤(N:ℝ) := by constructor <;> linarith
  have ex : ∃ (j s : ℤ), (s=1 ∨ s= -1) ∧ |(j:ℝ)-w|≤1 ∧
      2*((j:ℝ)-w)=s*x/2 := by
    have hf := Int.fract_nonneg w
    have hg := Int.fract_lt_one w
    have hw : (⌊w⌋:ℝ)=w-Int.fract w := by unfold Int.fract;ring
    change ∃ j s : ℤ, _ ∧ _ ∧ 2*((j:ℝ)-w)=(s:ℝ)*(4*min (Int.fract w) (1-Int.fract w))/2
    rcases le_total (Int.fract w) (1-Int.fract w) with q|q
    · refine ⟨⌊w⌋,-1,Or.inr rfl,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
      rw [min_eq_left q];push_cast;rw [hw];ring
    · refine ⟨⌊w⌋+1,1,Or.inl rfl,?_,?_⟩
      · push_cast;rw [abs_le];constructor <;> linarith
      · rw [min_eq_right q];push_cast;rw [hw];ring
  obtain ⟨j,s,hs,bj,eq⟩ := ex
  rw [abs_le] at bj
  have hj : 0≤j := by exact_mod_cast (show 0≤(j:ℝ) by linarith)
  let l := j.toNat
  have jl : (l:ℝ)=j := by exact_mod_cast Int.toNat_of_nonneg hj
  have room : 2*l+1≤N := by exact_mod_cast (show 2*(l:ℝ)+1≤N by linarith)
  let k := N-2*l-1
  have ne : N=2*l+k+1 := by unfold k;omega
  have ne' : (N:ℝ)=2*(l:ℝ)+k+1 := by exact_mod_cast ne
  refine ⟨⟨l,k,s,hs,ne,?_,phase_range _ _,hn⟩⟩
  change (k:ℝ)=center N-s*x/2
  unfold center;rw [←eq,←jl];linear_combination -ne' - ww

namespace Frame
variable (f : Frame n t)
def m := f.k/2
def right := n-f.l-2*f.m
theorem shape : n=f.l+2*f.m+f.right := by
  have h := f.form;unfold right m;omega
theorem approx :
    |(f.l:ℝ)-(R-1)/2*n|≤4 ∧ |(f.m:ℝ)-(2-R)/2*n|≤4 ∧
    |(f.right:ℝ)-(R-1)/2*n|≤4 := by
  have g : (n:ℝ)=2*(f.l:ℝ)+f.k+1 := by exact_mod_cast f.form
  have q : (n:ℝ)=(f.l:ℝ)+2*f.m+f.right := by exact_mod_cast f.shape
  have h : 2*(f.m:ℝ)≤f.k ∧ (f.k:ℝ)≤2*f.m+1 := by
    exact_mod_cast (show 2*f.m≤f.k ∧ f.k≤2*f.m+1 by unfold m;omega)
  have a := f.middle
  unfold center at a
  have z := f.limits
  rcases f.sign with s|s <;> rw [s] at a <;> push_cast at a <;>
    simp only [abs_le] <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [rb.1,rb.2]
theorem room : 10*rad+10≤f.m ∧ 10*rad+10≤f.l ∧ 10*rad+10≤f.right := by
  have b : 1000*((rad:ℝ)+1)≤n := by
    have a := f.big;unfold cutoff at a;exact_mod_cast (show 1000*(rad+1)≤n by omega)
  obtain ⟨l,m,r⟩ := f.approx
  simp only [abs_le] at l m r
  have x := mul_le_mul_of_nonneg_right rb.1.le (Nat.cast_nonneg (α:=ℝ) n)
  have y := mul_le_mul_of_nonneg_right rb.2.le (Nat.cast_nonneg (α:=ℝ) n)
  have a : 0≤(rad:ℝ) := by positivity
  exact_mod_cast (show 10*(rad:ℝ)+10≤f.m ∧ 10*(rad:ℝ)+10≤f.l ∧ 10*(rad:ℝ)+10≤f.right by
    refine ⟨?_,?_,?_⟩ <;> linarith)
def Near (e : Chord n) := close rad f.l e.1.val ∧ close rad (f.l+2*f.m) e.2.val
def idx (e : Chord n) := f.s*((span e:ℤ)-f.k)
def tag (e d : Chord n) := key (f.idx e) (imbalance e) (f.idx d) (imbalance d)
theorem basic (e : Chord n) (he : legalSingle e) :
    f.idx e%2=imbalance e%2 ∧ ((span e)%2≠0 ↔ f.idx e%2=(n:ℤ)%2) ∧
    (span e:ℤ)=f.k+f.s*f.idx e := by
  have a := f.form;have g := e.2.isLt
  unfold legalSingle at he
  unfold idx imbalance tailR span
  rcases f.sign with h|h <;> simp only [h,one_mul,neg_mul] <;> omega
end Frame
end PathLaw
