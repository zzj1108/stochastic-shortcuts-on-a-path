import Mobile
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}
open EndPell Finset Real
open scoped Classical
variable {J : ℕ} {b : Ticket} {L X Y : ℝ}

def six : Finset Ticket := {⟨1,.A,(3,0)⟩,⟨1,.C,(3,0)⟩,⟨1,.B,(3,1)⟩,
    ⟨1,.B,(5,3)⟩,⟨1,.D,(3,1)⟩,⟨1,.D,(5,3)⟩}

private theorem check6 : ∀ j : Row, ∀ a b : Fin 10,
    let z := (a.val:ℤ)
    let w := (b.val:ℤ)
    0<z → 3*w<2*z → Pell.norm z w=j.M 1 → Ticket.mk 1 j (z,w)∈six := by
  intro j;cases j <;> decide +kernel

theorem first_cat : cat 1=six := by
  ext b
  rw [mem_cat]
  constructor
  · intro g
    have l := g.hp;have u := g.cap
    have m := g.norm
    have p := g.red.1.1;have q := g.red.1.2.1;have w := g.red.2
    have e : b.h=1 := by omega
    rw [e] at m
    have v := Ticket.cap g
    norm_num at v
    have a : b.p.1.toNat<10 := by
      have x : b.p.1<10 := by nlinarith [v.1]
      omega
    have d : b.p.2.toNat<10 := by
      have x : b.p.2<10 := by nlinarith [v.2]
      omega
    have t := check6 b.r ⟨_,a⟩ ⟨_,d⟩
    simp only [Int.toNat_of_nonneg p.le,Int.toNat_of_nonneg q] at t
    simpa only [←e] using (t p w m)
  · simp only [six,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> constructor <;>
      norm_num [EndPell.seed,EndPell.good,Pell.norm,Row.M]

theorem first_counts :
    (chosen 1 (K*1)).card=2 ∧ (rim 1 true).card=2 ∧ (rim 1 false).card=4 ∧
    (cat 1).card=6 := by
  rw [chosen,rim,rim,first_cat]
  norm_num [six,filter_insert,filter_singleton,Ticket.mk.injEq]; decide +kernel

theorem jump : slope K=2 ∧ ∀ c : ℝ, K<c → c<2*K → slope c=6 := by
  have kp : 0<K := by linarith [scale.1]
  constructor
  · unfold slope;rw [div_self kp.ne',Nat.ceil_one]
    have a := first_counts.1;rw [mul_one] at a;exact_mod_cast a
  · intro c a b
    have h : ⌈c/K⌉₊=2 := by
      have x : 1<c/K := by rw [lt_div_iff₀ kp];linarith
      have y : c/K≤2 := (div_le_iff₀ kp).mpr b.le
      have u : 1<⌈c/K⌉₊ := by exact_mod_cast x.trans_le (Nat.le_ceil _)
      have v : ⌈c/K⌉₊≤2 := Nat.ceil_le.mpr (by norm_num;exact y)
      omega
    have e : chosen 2 c=cat 1 := by
      ext g
      rw [chosen,mem_filter,mem_cat,mem_cat]
      constructor
      · rintro ⟨v,w⟩
        have x : g.h≤1 := by
          by_contra! q
          have u : (2:ℝ)≤g.h := by exact_mod_cast (show 2≤g.h by omega)
          have t := mul_le_mul_of_nonneg_left u kp.le
          rcases w with w|⟨w,_⟩ <;> linarith
        exact ⟨v.hp,x,v.red,v.norm⟩
      · intro v
        have i : g.h=1 := by have := v.hp;have := v.cap;omega
        refine ⟨⟨v.hp,by omega,v.red,v.norm⟩,Or.inl ?_⟩
        rw [i,Nat.cast_one,mul_one];exact a
    unfold slope;rw [h,e,first_counts.2.2.2];norm_num

theorem square_example (d : Bool) :
    ∃ B : ℝ, ∀ X : ℝ, 1≤X →
      |totalCount (if d then K-1/√X else K+1/√X) X*rate-
        (if d then 1 else 4)*log X|≤B := by
  obtain ⟨B,h⟩ := moving (J:=1) (by decide) d
  refine ⟨B,fun X x => ?_⟩
  have xp : 0<X := by linarith
  have u := Real.one_le_sqrt.mpr x
  have ep : 0<1/√X := by positivity
  have m := h X _ x ep ((div_le_iff₀ (by positivity : 0<√X)).mpr (by linarith))
  have r : duration X (1/√X)=log X/2 := by
    rw [duration,one_div,log_inv,Real.log_sqrt xp.le]
    rw [max_eq_right (by linarith [log_nonneg x])];ring
  rw [r] at m; simp only [Nat.cast_one,mul_one] at m;have y := first_counts.1;rw [mul_one] at y;rw [y] at m
  cases d <;> simp only [Bool.false_eq_true,↓reduceIte,first_counts.2.1,first_counts.2.2.1,
    Nat.cast_one,mul_one] at m ⊢ <;> norm_num at m ⊢ <;> rw [abs_le] at m ⊢ <;> constructor <;> linarith only [m]

#print axioms jump
#print axioms square_example
end Ends
