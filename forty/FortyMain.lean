import Diagram
import Tilt
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Packed
noncomputable section

def loses (n a b d : ℕ) (t r : ℝ) :=
  let z := n-1-a
  ∃ p q : ℝ, 0<p ∧ p<1 ∧ 0<q ∧ q<1 ∧ odds q=t*odds p ∧
    mixed n (a,b) (a,z) (d,z) p q r < mixed n (a,b) (a,z) (d+1,z) p q r

theorem inverse {x : ℝ} (h : 0<x) : ∃ p, 0<p ∧ p<1 ∧ odds p=x := by
  have k : 0<1+x := by linarith
  refine ⟨x/(1+x),div_pos h k,(div_lt_one k).mpr (by linarith),?_⟩
  have u : 1-x/(1+x)≠0 := by
    have e := (div_lt_one k).mpr (by linarith : x<1+x)
    linarith
  unfold odds
  rw [div_eq_iff u]
  field_simp

theorem translate {n a b d : ℕ} {t r : ℝ} (ht : 0<t) (hr : 0<r) :
    let v := slide n a b d
    loses n a b d t r ↔ loss v.a v.b (-v.c) v.d t := by
  let v := slide n a b d
  let z := n-1-a
  have link {p q : ℝ} (hp : p<1) (hq : q<1) (e : odds q=t*odds p) :
      mixed n (a,b) (a,z) (d,z) p q r < mixed n (a,b) (a,z) (d+1,z) p q r ↔
      response v.a v.b (-v.c) v.d (odds p) (t*odds p)<0 := by
    have k := mul_pos (mul_pos hr (sub_pos.mpr hp)) (sub_pos.mpr hq)
    have cancel (y : ℝ) : r*(1-p)*(1-q)*y < 0 ↔ y<0 := by
      constructor
      · intro h;by_contra! u;exact (not_lt.mpr (mul_nonneg k.le u)) h
      · exact mul_neg_of_pos_of_neg k
    rw [← sub_neg,conditioning _ _ _ _ _ r hp hq,cancel,e]
    rfl
  constructor
  · rintro ⟨p,q,i,j,_,k,e,u⟩
    exact ⟨odds p,positive_odds i j,(link j k e).mp u⟩
  · rintro ⟨x,hx,k⟩
    obtain ⟨p,i,j,rfl⟩ := inverse hx
    obtain ⟨q,u,w,e⟩ := inverse (mul_pos ht hx)
    exact ⟨p,q,i,j,u,w,e,(link j w e).mpr k⟩

theorem three_cutoffs {t r : ℝ} (ht : 0<t) (hr : 0<r) :
    (loses 18 2 10 6 t r ↔ critical 24 3 19 2 < t) ∧
    (loses 26 3 15 9 t r ↔ critical 51 5 39 3 < t) ∧
    (loses 40 5 23 14 t r ↔ critical 135 9 66 6 < t) := by
  simp only [translate ht hr,order18,order26,order40]
  norm_num
  refine ⟨?_,?_,?_⟩ <;> apply cutoff <;> first | assumption | norm_num

theorem sensitivity {r : ℝ} (hr : 0<r) :
    loses 18 2 10 6 (997/1000) r ∧ loses 26 3 15 9 (997/1000) r ∧
    ¬ loses 40 5 23 14 (997/1000) r ∧ loses 40 5 23 14 (998/1000) r := by
  have t : (0:ℝ)<997/1000 := by norm_num
  have u : (0:ℝ)<998/1000 := by norm_num
  simp only [translate t hr,translate u hr,order18,order26,order40]
  norm_num
  rw [criterion (by norm_num : (0:ℝ)<24) (by norm_num : (0:ℝ)<2) t,
    criterion (by norm_num : (0:ℝ)<51) (by norm_num : (0:ℝ)<3) t,
    criterion (by norm_num : (0:ℝ)<135) (by norm_num : (0:ℝ)<6) t,
    criterion (by norm_num : (0:ℝ)<135) (by norm_num : (0:ℝ)<6) (by norm_num : (0:ℝ)<499/500)]
  norm_num

theorem narrow : 99789465/100000000 < critical 135 9 66 6 ∧
    critical 135 9 66 6 < 99789466/100000000 := by
  have hi : (0:ℝ)<99789466/100000000 := by norm_num
  have lo : (0:ℝ)<997894651/1000000000 := by norm_num
  have eq (t : ℝ) (ht : 0<t) : critical 135 9 66 6 < t ↔ 9<t*66 ∧
      4*(t*6)*135 < (t*66-9)^2 :=
    (cutoff (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht).symm.trans
      (criterion (by norm_num) (by norm_num) ht)
  constructor
  · have h : ¬ critical 135 9 66 6 < 997894651/1000000000 := by rw [eq _ lo];norm_num
    exact lt_of_lt_of_le (by norm_num) (not_lt.mp h)
  · rw [eq _ hi];norm_num

theorem global_return :
    ∃ p q r : ℝ, 0<p ∧ p<q ∧ q<r ∧ r<1 ∧
      optimal (score 40 (5,23) (5,34) (14,34)) p ∧
      ¬ optimal (score 40 (5,23) (5,34) (14,34)) q ∧
      optimal (score 40 (5,23) (5,34) (14,34)) r := by
  rw [core_triple.2]
  exact ⟨4/5,19/23,17/20,by norm_num,by norm_num,by norm_num,by norm_num,
    transition.1,transition.2.2.1,transition.2.2.2.1⟩

#print axioms translate
#print axioms three_cutoffs
#print axioms sensitivity
#print axioms narrow
#print axioms global_return
end
end Packed
