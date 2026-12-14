import Tickets
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}
open EndPell Finset Real
open scoped Classical
variable {J : ℕ} {b : Ticket} {L X Y : ℝ}

def base : ℝ := 3+2*R
def rate := Real.log base
theorem rate_pos : 0<rate := log_pos (by unfold base;linarith [rb.1])
def sel (L X : ℝ) (P : ℕ → Prop) :=
  (range (⌊X⌋₊+1)).filter fun n : ℕ => L<(n:ℝ) ∧ (n:ℝ)≤X ∧ P n
theorem mem_sel {P : ℕ → Prop} : n∈sel L X P ↔ L<(n:ℝ) ∧ (n:ℝ)≤X ∧ P n := by
  simp only [sel,mem_filter,mem_range,Nat.lt_succ_iff]
  refine ⟨And.right,fun g => ⟨?_,g⟩⟩
  exact Nat.le_floor g.2.1
namespace Ticket
def visits (b : Ticket) (L X : ℝ) := sel L X fun n => ∃ i, b.sz i=n
def emb (b : Ticket) (i : ℕ) := ((b.coord i).1:ℝ)+R*(b.coord i).2
theorem emb_mul (b : Ticket) (k : ℕ) : b.emb (k+1)=b.emb k*base := by
  unfold emb base;rw [step];simp only [Pell.step];push_cast
  linear_combination (-2*((b.coord k).2:ℝ))*rsq
theorem compare (a : b.OK J) (k : ℕ) :
    (b.sz k:ℝ)≤3*b.emb k ∧ b.emb k≤2*b.sz k := by
  have h := coordPos a k
  have e : (b.sz k:ℝ)=(b.coord k).1+((b.coord k).2:ℝ)+b.r.lag := by exact_mod_cast sz_eq a k
  have v : 1≤((b.coord k).1:ℝ) := by exact_mod_cast h.1
  have u : 0≤((b.coord k).2:ℝ) := by exact_mod_cast h.2
  have l : 0≤(b.r.lag:ℝ) ∧ (b.r.lag:ℝ)≤2 := by cases b.r <;> norm_num [Row.lag]
  unfold emb
  constructor <;> linarith only [e,v,u,l,mul_le_mul_of_nonneg_right rb.1.le u,
    mul_le_mul_of_nonneg_right rb.2.le u]

theorem log_emb (a : b.OK J) (k : ℕ) :
    log (b.emb k)=log (b.emb 0)+k*rate := by
  induction k with
  | zero => simp
  | succ k ih =>
    have p : 0<(b.sz k:ℝ) := by exact_mod_cast (growth a k).1
    have u : 0<b.emb k := by linarith [(compare a k).1]
    rw [emb_mul,Real.log_mul u.ne' (show base≠0 by unfold base;linarith [rb.1]),ih]
    unfold rate;push_cast;ring

theorem mark (a : b.OK J) (lo : (b.sz 0:ℝ)≤Y) :
    ∃ q : ℕ, (∀ k, (b.sz k:ℝ)≤Y ↔ k<q) ∧
      |log (b.emb 0)+q*rate-log Y|≤log 16 := by
  have grow : ∃ k, Y<(b.sz k:ℝ) := by
    obtain ⟨k,h⟩ := exists_nat_gt Y
    exact ⟨k,h.trans_le (by exact_mod_cast (sz_mono a).id_le k)⟩
  let q := Nat.find grow
  have gt : Y<(b.sz q:ℝ) := Nat.find_spec grow
  have p : ∀ k, (b.sz k:ℝ)≤Y ↔ k<q := by
    intro k
    refine ⟨fun h => ?_,fun h => not_lt.mp (Nat.find_min grow h)⟩
    exact (sz_mono a).lt_iff_lt.mp (by exact_mod_cast h.trans_lt gt)
  refine ⟨q,p,?_⟩
  have q0 := (p 0).mp lo
  have qp := (p (q-1)).mpr (by omega)
  have adj : (b.sz q:ℝ)≤8*b.sz (q-1) := by
    exact_mod_cast (show b.sz q≤8*b.sz (q-1) by
      have x := (growth a (q-1)).2.2
      rwa [Nat.sub_add_cancel q0] at x)
  have yp := lt_of_lt_of_le (show 0<(b.sz 0:ℝ) by exact_mod_cast (growth a 0).1) lo
  obtain ⟨l,r⟩ := compare a q
  have ep : 0<b.emb q := by linarith
  have d := log_le_log yp (show Y≤16*b.emb q by linarith)
  have e := log_le_log ep (show b.emb q≤16*Y by linarith)
  rw [Real.log_mul (by norm_num) ep.ne'] at d
  rw [Real.log_mul (by norm_num) yp.ne'] at e
  rw [←log_emb a,abs_le];constructor <;> linarith only [d,e]

theorem count (a : b.OK J) (lo : (b.sz 0:ℝ)≤L) (lx : L≤X) :
    |((b.visits L X).card:ℝ)*rate-(log X-log L)|≤2*log 16 := by
  obtain ⟨i,ai,bi⟩ := mark a lo
  obtain ⟨j,aj,bj⟩ := mark a (lo.trans lx)
  have ij : i≤j := by
    by_contra! h
    exact (lt_irrefl j) ((aj j).mp (((ai j).mpr h).trans lx))
  have eq : (Ico i j).card=(b.visits L X).card := by
    apply card_bij (fun k _ => b.sz k)
    · intro k m
      rw [mem_Ico] at m
      exact mem_sel.mpr ⟨lt_of_not_ge (fun h => (not_lt.mpr m.1) ((ai k).mp h)),
        (aj k).mpr m.2,k,rfl⟩
    · exact fun _ _ _ _ e => (sz_mono a).injective e
    · intro m h
      obtain ⟨x,y,k,rfl⟩ := mem_sel.mp h
      exact ⟨k,mem_Ico.mpr ⟨le_of_not_gt (fun h => not_le.mpr x ((ai k).mpr h)),(aj k).mp y⟩,rfl⟩
  rw [←eq,Nat.card_Ico,Nat.cast_sub ij,abs_le]
  constructor <;> linarith only [abs_le.mp bi,abs_le.mp bj]
#print axioms count
end Ticket
end Ends
