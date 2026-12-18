import FailuresMain
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k : ℕ} {x y z a b : V}
variable {H : Net V} {F : Finset (V×V)}
def code (G H : Net V) (x y : V) :=
  if x=y then 0 else if y∈H.N x then 1 else if y∈G.N x then 4 else
    if routes H x y=0 then 3 else 2
theorem path_two (_n : x≠y) (m : y∉H.N x) :
    0<routes H x y ↔ Walk H.E x y 2:=by
  rw [routes,if_neg m,zero_add,card_pos]
  constructor
  · rintro ⟨a,t⟩
    obtain ⟨f,g⟩:=mem_inter.mp t
    exact .cons f (.cons (H.sym g) (.nil y))
  · intro w
    obtain ⟨a,p,q⟩:=walk_two w rfl
    exact ⟨a,mem_inter.mpr ⟨p,H.sym q⟩⟩
theorem Moore.distances (h : Moore G k) (g : F.card<k) (x y : V) :
    IsDist (live G F).E x y (code G (live G F) x y):=by
  let H:=live G F
  have t : H.E=damaged G F:=by funext a b;exact propext (live_iff G F a b)
  change IsDist H.E x y (code G H x y)
  unfold code
  by_cases n : x=y
  · subst y;rw [if_pos rfl];exact ⟨.nil _,fun _ _=>Nat.zero_le _⟩
  rw [if_neg n]
  by_cases f : y∈H.N x
  · rw [if_pos f]
    exact ⟨.cons f (.nil _),fun r w=>by by_contra! q;exact n (walk_zero w (by omega))⟩
  rw [if_neg f]
  by_cases e : y∈G.N x
  · rw [if_pos e,t]
    exact h.four g e (fun p=>f ((live_iff G F x y).mpr p))
  rw [if_neg e]
  have l (r : ℕ) (w : Walk H.E x y r) : 2≤r:=by
    have i : r≠0:=fun a=>n (walk_zero w a)
    have j : r≠1:=fun a=>f (walk_one w a)
    omega
  by_cases z : routes H x y=0
  · rw [if_pos z]
    have b (r : ℕ) (w : Walk H.E x y r) : 3≤r:=by
      have u:=l r w
      by_contra! a
      rw [show r=2 by omega] at w
      have:=(path_two n f).mpr w
      omega
    obtain ⟨r,a,w⟩:=h.three g n e
    rw [←t] at w
    have j:=b r w
    rw [show r=3 by omega] at w
    exact ⟨w,b⟩
  rw [if_neg z]
  exact ⟨(path_two n f).mp (Nat.pos_of_ne_zero z),l⟩

variable [Fintype V]
def countD (G H : Net V) (i : ℕ) :=
  ∑ x,∑ y∈others x, (if code G H x y=i then 1 else 0 : ℕ)
theorem Moore.histogram (h : Moore G k) (u : subgraph H G) :
    countD G H 4=mass H k ∧
    countD G H 1+countD G H 4=Fintype.card V*k ∧
    countD G H 3+countD G H 4=lost H ∧
    countD G H 1+countD G H 2+countD G H 3+countD G H 4=Fintype.card V*k^2:=by
  have ind (A : Net V) (x : V) :
      ∑ y∈others x, (if y∈A.N x then 1 else 0 : ℕ)=(A.N x).card:=by
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext y
    simp only [mem_filter,others,mem_erase,mem_univ,and_true]
    exact ⟨fun t=>t.2,fun t=>⟨fun e=>A.loop _ (e ▸ t),t⟩⟩
  have a : countD G H 1 = ∑ x,(H.N x).card:=by
    unfold countD
    apply sum_congr rfl
    intro x _
    rw [←ind H x]
    apply sum_congr rfl
    intro y j
    have n:=(mem_erase.mp j).1.symm
    simp only [code,if_neg n]
    split_ifs <;>omega
  have b : countD G H 1+countD G H 4=Fintype.card V*k:=by
    unfold countD
    rw [←sum_add_distrib]
    calc
      _ = ∑ _x : V,k:=by
        apply sum_congr rfl
        intro x _
        rw [←h.deg x,←ind G x,←sum_add_distrib]
        apply sum_congr rfl
        intro y j
        have n:=(mem_erase.mp j).1.symm
        by_cases p : y∈H.N x
        · simp [code,n,p,u x p]
        · simp only [code,if_neg n,if_neg p];split_ifs <;>omega
      _ = _:=by simp
  have c : countD G H 1+mass H k=Fintype.card V*k:=by
    rw [a,mass,←sum_add_distrib]
    simp only [deficit,Nat.add_sub_of_le (h.cap u _)]
    simp
  refine ⟨by omega,b,?_,?_⟩
  · unfold countD lost missing
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro y j
    have n:=(mem_erase.mp j).1.symm
    have p:=h.thin u n
    by_cases f : y∈H.N x
    · have q : 1≤routes H x y:=by simp [routes,f]
      simp [code,n,f,show routes H x y=1 by omega]
    by_cases e : y∈G.N x
    · have g : routes H x y=0:=by
        rw [routes,if_neg f,zero_add,card_eq_zero]
        by_contra q
        obtain ⟨z,v⟩:=Finset.nonempty_iff_ne_empty.mpr q
        exact h.triangle e (u _ (mem_inter.mp v).1) (u _ (mem_inter.mp v).2)
      simp [code,n,f,e,g]
    simp only [code,if_neg n,if_neg f,if_neg e]
    split_ifs <;>norm_num <;>omega
  · unfold countD
    simp only [←sum_add_distrib]
    calc
      _ = ∑ _x : V,k^2:=by
        apply sum_congr rfl
        intro x _
        have m : ∑ y∈others x,routes G x y=k^2:=by rw [row];simp [h.deg,pow_two]
        rw [←m]
        apply sum_congr rfl
        intro y j
        have n:=(mem_erase.mp j).1.symm
        rw [h.unique x y n,code,if_neg n]
        split_ifs <;>omega
      _ = _:=by simp

theorem Moore.matching_counts (h : Moore G k) (u : subgraph H G) (s : spreadOut H k) :
    countD G H 4=mass H k ∧
    countD G H 3+2*mass H k=2*k*mass H k ∧
    countD G H 1+mass H k=Fintype.card V*k ∧
    countD G H 2+countD G H 3+Fintype.card V*k=Fintype.card V*k^2:=by
  have a:=h.histogram u
  have b:=h.reach_loss u
  rw [(moments H k).2.2.1.mpr s] at b
  omega
#print axioms Moore.distances
#print axioms Moore.histogram
#print axioms Moore.matching_counts
end Shortcuts.Horizon
