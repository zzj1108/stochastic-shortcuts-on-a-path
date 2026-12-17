import Prediction28
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace LimitPath
noncomputable section
open Filter Topology
variable {a x y z p c : ℝ}

def iterate28 (n : ℕ) (p : ℝ) : Output4 := Nat.rec (motive:=fun _=>Output4) 0 (fun _ v=>map28 p v) n

theorem iterate28_succ (n : ℕ) (p : ℝ) : iterate28 (n+1) p=map28 p (iterate28 n p) := rfl

theorem iterate_poly28 (n : ℕ) : OutPoly28 (iterate28 n) := by
  induction n with
  | zero => exact ⟨Poly28.const 0,Poly28.const 0,Poly28.const 0,Poly28.const 0⟩
  | succ n h => exact step_poly28 h

theorem iter_cont28 (n : ℕ) : Continuous (iterate28 n) := by
  induction n with
  | zero => exact continuous_const
  | succ n h =>
    have e : iterate28 (n+1)=fun p=>predicted (lift28 p (iterate28 n p)) := by
      funext p; exact iterate28_succ n p
    rw [e]
    apply Continuous.comp (f:=fun p=>lift28 p (iterate28 n p)) predicted_cont
    unfold lift28
    fun_prop

theorem lift_step28 (p t : ℝ) (w z : Output4) :
    lift28 p (w+t • z)=lift28 p w+(p*t) • ((0,z) : Input5) := by
  rcases z with ⟨a,x,y,b⟩
  simp [lift28, Prod.mk.injEq,smul_eq_mul]
  repeat' first | constructor | ring

/-- Exact residual factorization, simultaneous for every fixed point. -/
theorem factor28 (n : ℕ) :
    ∃ E : ℝ × Output4 → Output4, Continuous E ∧ ∀ p v, map28 p v=v →
      v=iterate28 n p + p^n • E (p,v) := by
  obtain ⟨D,cD,rD⟩:=difference28
  induction n with
  | zero =>
    refine ⟨fun v=>v.2,continuous_snd,?_⟩
    intro p v _
    simp [iterate28]
  | succ n h =>
    obtain ⟨E,cE,rE⟩:=h
    refine ⟨fun u=>D (lift28 u.1 u.2,lift28 u.1 (iterate28 n u.1),(0,E u)),?_,?_⟩
    · have cI:=iter_cont28 n
      unfold lift28
      fun_prop
    intro p v g
    have m : lift28 p v=lift28 p (iterate28 n p)+p^(n+1) • ((0,E (p,v)) : Input5) := by
      calc
        _ = lift28 p (iterate28 n p+p^n • E (p,v)) := congrArg (lift28 p) (rE p v g)
        _ = _ := by rw [lift_step28,pow_succ']
    rw [iterate28_succ]
    exact g.symm.trans (rD _ _ _ _ m)

def center28 : Output4 := (ca,cx,cy,cz)

theorem all_orders28 (n : ℕ) : ∃ w : Output4, ∀ (p a x y z : ℕ → ℝ),
    (∀ i, Tiny (p i)) → Tendsto p atTop (𝓝 0) →
    (∀ i, Canonical (p i) (a i) (x i) (y i) (z i)) →
    Tendsto (fun i=> ((p i)^n)⁻¹ • (output4 (p i) (a i) (x i) (y i) (z i)-iterate28 n (p i)))
      atTop (𝓝 w) := by
  obtain ⟨E,hE,rE⟩:=factor28 n
  refine ⟨E (0,center28),?_⟩
  intro p a x y z h l o
  have h0:=l.prodMk_nhds (second_limits h l o)
  apply (hE.continuousAt.tendsto.comp h0).congr'
  refine Eventually.of_forall fun i=>?_
  have e:=rE _ _ (fixed28 (h i) (o i))
  dsimp only [Function.comp_apply]
  conv_rhs => rw [e,add_sub_cancel_left,inv_smul_smul₀ (pow_ne_zero _ (h i).1.ne')]

def approxGap28 (n : ℕ) (p : ℝ) :=
  V*p+p^2*((iterate28 n p).2.2.2-(iterate28 n p).2.2.1)

theorem gap_poly28 (n : ℕ) : Poly28 (approxGap28 n) := by
  obtain ⟨_,_,a0,b0⟩:=iterate_poly28 n
  unfold approxGap28
  simp only [pow_two]
  exact ((Poly28.const V).mul Poly28.id).add ((Poly28.id.mul Poly28.id).mul (b0.sub a0))

theorem gap_orders28 (n : ℕ) : ∃ w : ℝ, ∀ (p a x y z : ℕ → ℝ),
    (∀ i, Tiny (p i)) → Tendsto p atTop (𝓝 0) →
    (∀ i, Canonical (p i) (a i) (x i) (y i) (z i)) →
    Tendsto (fun i=> (z i-y i-approxGap28 n (p i))/(p i)^(n+2))
      atTop (𝓝 w) := by
  obtain ⟨w,h0⟩:=all_orders28 n
  refine ⟨w.2.2.2-w.2.2.1,?_⟩
  intro p a x y z h l o
  have cv : Continuous (fun u : Output4=>u.2.2.2-u.2.2.1):=by fun_prop
  apply (cv.continuousAt.tendsto.comp (h0 p a x y z h l o)).congr'
  refine Eventually.of_forall fun i=>?_
  have hp:=(h i).1
  simp only [Function.comp_apply,output4,approxGap28,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul,pow_add]
  field_simp
  ring

#print axioms iterate_poly28
#print axioms factor28
#print axioms all_orders28
#print axioms gap_orders28
end
end LimitPath
