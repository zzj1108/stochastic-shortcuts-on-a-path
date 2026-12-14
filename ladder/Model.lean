import Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Ladder
open Shortcuts
def valid (n : ℤ) (e : Edge) := 0≤e.1 ∧ e.1+1<e.2 ∧ e.2<n
def links (n : ℤ) : Net → Fin n.toNat → Fin n.toNat → Prop
  | [] => PathAdj
  | (a,b)::s => fun i j=> links n s i j ∨ (i.val=(a:ℤ) ∧ j.val=(b:ℤ)) ∨
    (i.val=(b:ℤ) ∧ j.val=(a:ℤ))
theorem nonneg (s : Net) (i j : ℤ) : 0≤dist s i j := by
  induction s generalizing i j with
  | nil => rw [dist];omega
  | cons e s ih =>
    obtain ⟨a,b⟩ := e;rw [dist]
    have := ih i j;have := ih i a;have := ih b j;have := ih i b;have := ih a j;omega

theorem graph (n : ℤ) (s : Net) (h : ∀ e∈s, valid n e) :
    ExactMetric (links n s) (fun i j=>(dist s i.val j.val).toNat) := by
  induction s with
  | nil =>
    have eq : (fun i j : Fin n.toNat=>(dist [] i.val j.val).toNat)=pathDist := by
      funext i j;unfold pathDist;rw [dist];omega
    rw [eq];exact pathExact _
  | cons e s ih =>
    obtain ⟨a,b⟩ := e
    have v := h (a,b) (List.mem_cons_self ..)
    simp only [valid] at v
    let p : Fin n.toNat := ⟨a.toNat,by omega⟩
    let q : Fin n.toNat := ⟨b.toNat,by omega⟩
    have ap : (p.val : ℤ)=a := by unfold p;dsimp;omega
    have bq : (q.val : ℤ)=b := by unfold q;dsimp;omega
    have r : links n ((a,b)::s) = addEdge (links n s) p q := by
      funext i j
      simp only [links,addEdge,← Fin.val_inj,← Int.ofNat_inj,ap,bq]
    have eq : (fun i j : Fin n.toNat=>(dist ((a,b)::s) i.val j.val).toNat) =
        relax (fun i j=>(dist s i.val j.val).toNat) p q := by
      funext i j
      rw [dist];simp only [relax,ap,bq]
      have := nonneg s i.val a;have := nonneg s b j.val
      have := nonneg s i.val b;have := nonneg s a j.val;omega
    rw [eq,r]
    exact insertExact (ih (fun f hf=>h _ (List.mem_cons_of_mem _ hf))) p q

structure Layout where
  f : Edge
  g : Edge
  h : Edge
def legal (n : ℤ) (w : Layout) := valid n w.f ∧ valid n w.g ∧ valid n w.h ∧
  w.f≠w.g ∧ w.f≠w.h ∧ w.g≠w.h
def single (n : ℤ) (w : Layout) := cost n [w.f]+cost n [w.g]+cost n [w.h]
def double (n : ℤ) (w : Layout) := cost n [w.f,w.g]+cost n [w.f,w.h]+cost n [w.g,w.h]
def triple (n : ℤ) (w : Layout) := cost n [w.f,w.g,w.h]
noncomputable section
def fuel (n : ℤ) (w : Layout) (x : ℝ) :=
  (single n w:ℝ)+(double n w:ℝ)*x+(triple n w:ℝ)*x^2
def delta (n : ℤ) (a b : Layout) (x : ℝ) := fuel n a x-fuel n b x
def expected (n : ℤ) (w : Layout) (p : ℝ) :=
  (1-p)^3*cost n []+p*(1-p)^2*single n w+p^2*(1-p)*double n w+p^3*triple n w
def optimal (n : ℤ) (w : Layout) (p : ℝ) :=
  legal n w ∧ ∀ v, legal n v → expected n w p≤expected n v p
def odds (p : ℝ) := p/(1-p)
theorem factor (n : ℤ) (a b : Layout) {p : ℝ} (u : p<1) :
    expected n a p-expected n b p=p*(1-p)^2*delta n a b (odds p) := by
  have m : (1:ℝ)-p≠0 := by linarith
  unfold expected delta fuel odds;field_simp;ring
theorem beats {n : ℤ} {a b : Layout} {p : ℝ} (h : 0<p) (u : p<1)
    (d : 0<delta n a b (odds p)) : expected n b p<expected n a p := by
  rw [← sub_pos,factor n a b u]
  exact mul_pos (mul_pos h (pow_pos (sub_pos.mpr u) _)) d
theorem reject {n : ℤ} {a b : Layout} {p : ℝ} (h : 0<p) (u : p<1)
    (l : legal n b) (d : 0<delta n a b (odds p)) : ¬optimal n a p :=
  fun t=> not_le.mpr (beats h u d) (t.2 b l)
theorem odds_pos {p : ℝ} (h : 0<p) (u : p<1) : 0<odds p :=
  div_pos h (sub_pos.mpr u)
end
#print axioms graph
#print axioms factor
end Ladder
