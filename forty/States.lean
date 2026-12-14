import GraphModel
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace Packed

structure Four where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def diff (x y : Four) : Four := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def active (n : ℕ) (f g h : Edge) : Four :=
  ⟨saving n (table n [h]),saving n (table n [h,f]),
    saving n (table n [h,g]),saving n (table n [h,g,f])⟩
def fastActive (n : ℕ) (f g h : Edge) : Four :=
  ⟨gain n (one n h),gain n (two n f h),
    gain n (two n g h),gain n (relax (two n f g) h)⟩

theorem active_eq {n : ℕ} {f g h : Edge} (hn : n≤40) (u : ok n f) (v : ok n g) (w : ok n h) :
    fastActive n f g h = active n f g h := by
  have m := first n
  unfold fastActive two one initial
  rw [exactUpdate hn m.bd u,exactUpdate hn m.bd v,exactUpdate hn m.bd w,
    exactUpdate hn (m.next f).bd v,exactUpdate hn (m.next f).bd w,
    exactUpdate hn (m.next g).bd w,exactUpdate hn ((m.next f).next g).bd w]
  rw [saved hn (m.next h),saved hn ((m.next f).next h),saved hn ((m.next g).next h),
    saved hn (((m.next f).next g).next h)]
  rfl

def slide (n a b d : ℕ) :=
  diff (active n (a,b) (a,n-1-a) (d,n-1-a))
       (active n (a,b) (a,n-1-a) (d+1,n-1-a))

theorem computeSlide {n a b d : ℕ} (hn : n≤40) (u : ok n (a,b)) (v : ok n (a,n-1-a))
    (w : ok n (d,n-1-a)) (z : ok n (d+1,n-1-a)) :
    slide n a b d =
    diff (fastActive n (a,b) (a,n-1-a) (d,n-1-a))
         (fastActive n (a,b) (a,n-1-a) (d+1,n-1-a)) := by
  rw [active_eq hn u v w,active_eq hn u v z];rfl

theorem order18 : slide 18 2 10 6 = ⟨24,3,-19,2⟩ := by
  rw [computeSlide] <;> first | (unfold ok;decide) | decide +kernel
theorem order26 : slide 26 3 15 9 = ⟨51,5,-39,3⟩ := by
  rw [computeSlide] <;> first | (unfold ok;decide) | decide +kernel
theorem order40 : slide 40 5 23 14 = ⟨135,9,-66,6⟩ := by
  rw [computeSlide] <;> first | (unfold ok;decide) | decide +kernel
#print axioms order18
#print axioms order26
#print axioms order40
end Packed
