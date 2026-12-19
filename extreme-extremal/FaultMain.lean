import DefectMain
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k : ℕ} {x y z a b : V}
theorem Moore.triangle (h : Moore G k) (e : y∈G.N x) (p : z∈G.N x) (q : z∈G.N y) : False := by
  have n : x≠y:=by rintro rfl;exact G.loop x e
  have g:=h.unique x y n
  rw [routes,if_pos e] at g
  have a:=card_pos.mpr (show (G.N x ∩ G.N y).Nonempty from ⟨z,mem_inter.mpr ⟨p,q⟩⟩)
  omega

theorem Moore.via (h : Moore G k) (n : x≠y) (e : y∉G.N x) :
    ∃ z,z∈G.N x ∧ z∈G.N y := by
  have g:=h.unique x y n
  rw [routes,if_neg e,zero_add] at g
  obtain ⟨z,v⟩:=card_pos.mp (show 0<(G.N x ∩ G.N y).card by omega)
  exact ⟨z,mem_inter.mp v⟩

theorem Moore.only (h : Moore G k) (n : x≠y)
    (p : a∈G.N x) (q : a∈G.N y) (r : b∈G.N x) (s : b∈G.N y) : a=b:=by
  have e : y∉G.N x:=fun g=>h.triangle g p q
  have g:=h.unique x y n
  rw [routes,if_neg e,zero_add] at g
  obtain ⟨z,t⟩:=card_eq_one.mp g
  have f : a∈G.N x ∩ G.N y:=mem_inter.mpr ⟨p,q⟩
  have j : b∈G.N x ∩ G.N y:=mem_inter.mpr ⟨r,s⟩
  rw [t,mem_singleton] at f j
  exact f.trans j.symm

def IsDist (S : V→V→Prop) (x y : V) (r : ℕ) :=
  Walk S x y r ∧ ∀ m,Walk S x y m → r≤m

def damaged (G : Net V) (F : Finset (V×V)) (a b : V) :=
  b∈G.N a ∧ (a,b)∉F ∧ (b,a)∉F

variable {S : V→V→Prop}
theorem walk_two {m : ℕ} (w : Walk S x y m) (g : m=2) :
    ∃ a,S x a ∧ S a y:=by
  cases w with
  | nil=>omega
  | cons e t=>exact ⟨_,e,walk_one t (by omega)⟩

theorem Moore.no_short (h : Moore G k) (e : y∈G.N x)
    (sub : ∀ i j,S i j → j∈G.N i) (f : ¬S x y) (m : ℕ) (w : Walk S x y m) : 4≤m:=by
  by_contra! g
  have n : x≠y:=by rintro rfl;exact G.loop x e
  have u : m≠0:=fun z=>n (walk_zero w z)
  have v : m≠1:=fun z=>f (walk_one w z)
  by_cases z : m=2
  · obtain ⟨a,p,q⟩:=walk_two w z
    exact h.triangle e (sub _ _ p) (G.sym (sub _ _ q))
  cases w with
  | nil=>omega
  | @cons _ a _ _ p t=>
    obtain ⟨b,q,r⟩:=walk_two t (by omega)
    have j : x≠b:=by rintro rfl;exact f r
    have i : a=y:=h.only j (sub _ _ p) (G.sym (sub _ _ q)) e (sub _ _ r)
    exact f (i ▸ p)

theorem Moore.turn (h : Moore G k) (e : y∈G.N x)
    (p : a∈G.N x) (i : a≠y) (q : b∈G.N y) (j : b≠x) :
    ∃ c,c∈G.N a ∧ c∈G.N b ∧ c≠x ∧ c≠y:=by
  have t : a≠b:=by rintro rfl;exact h.triangle e p q
  have m : b∉G.N a:=by
    intro g
    exact i (h.only (Ne.symm j) p (G.sym g) e (G.sym q))
  obtain ⟨c,u,v⟩:=h.via t m
  exact ⟨c,u,v,by rintro rfl;exact h.triangle e (G.sym v) q,
    by rintro rfl;exact h.triangle e p (G.sym u)⟩

theorem Moore.single_edge (h : Moore G k) (hk : 2≤k) (e : y∈G.N x) :
    IsDist (damaged G {(x,y)}) x y 4:=by
  have next (a b : V) : ∃ c,c∈G.N a ∧ c≠b:=by
    by_contra! f
    have s : G.N a ⊆ {b}:=fun i hi=>mem_singleton.mpr (f i hi)
    have j:=card_le_card s
    rw [h.deg,card_singleton] at j
    omega
  obtain ⟨a,p,i⟩:=next x y
  obtain ⟨b,q,j⟩:=next y x
  obtain ⟨c,u,v,r,s⟩:=h.turn e p i q j
  have g : x≠y:=by rintro rfl;exact G.loop x e
  have d₁ : damaged G {(x,y)} x a:=by simp [damaged,p,i,g,g.symm]
  have d₂ : damaged G {(x,y)} a c:=by simp [damaged,u,r,s]
  have d₃ : damaged G {(x,y)} c b:=by simp [damaged,G.sym v,r,s]
  have d₄ : damaged G {(x,y)} b y:=by simp [damaged,G.sym q,j,g,g.symm]
  exact ⟨.cons d₁ (.cons d₂ (.cons d₃ (.cons d₄ (.nil y)))),
    h.no_short e (fun _ _ z=>z.1) (by simp [damaged])⟩
#print axioms Moore.via
#print axioms Moore.only
#print axioms Moore.turn
#print axioms Moore.no_short
#print axioms Moore.single_edge
theorem Moore.multiplicity (h : Moore G k) (e : y∈G.N x) :
    ((G.N x).erase y ×ˢ (G.N y).erase x).card=(k-1)^2 ∧
    ∀ a∈(G.N x).erase y,∀ b∈(G.N y).erase x, ∃! c,c∈G.N a ∧ c∈G.N b:=by
  constructor
  · rw [card_product,card_erase_of_mem e,card_erase_of_mem (G.sym e),h.deg,h.deg,pow_two]
  intro a i b j
  obtain ⟨p,r⟩:=mem_erase.mp i
  obtain ⟨q,s⟩:=mem_erase.mp j
  have t : a≠b:=by rintro rfl;exact h.triangle e r s
  obtain ⟨c,u,v,_⟩:=h.turn e r p s q
  exact ⟨c,⟨u,v⟩,fun _ w=>h.only t w.1 w.2 u v⟩
#print axioms Moore.multiplicity
end Shortcuts.Horizon
