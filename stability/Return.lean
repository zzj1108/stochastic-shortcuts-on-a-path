import Limits
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
open Filter Topology

/-- The same layout minimizes at a and c, and loses by at least d at b. -/
def Pattern (k : ℕ) (a b c d : ℝ) :=
  ∃ u w : Layout k, Best u a ∧ Best u c ∧ w∈box k ∧ energy w b + d ≤ energy u b

def Witness (n k : ℕ) (a b c d ε : ℝ) :=
  ∃ v z : Plan n k, Near v a ε ∧ Near v c ε ∧ Legal z ∧ value z b + d ≤ value v b + ε

def budget (n k r : ℕ) : ℝ := (2+(k:ℝ)*(4*r+5))/n

def Asymptotic (k : ℕ) (a b c d : ℝ) :=
  ∃ (n : ℕ→ℕ) (ε : ℕ→ℝ), Tendsto n atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧
    (∀ j, 0≤ε j) ∧ ∀ j, Witness (n j) k a b c d (ε j)

variable {a b c d p : ℝ} {k r n : ℕ} {u : Layout k} {v : Plan n k}

theorem pair_bound (hn : 0<n) (hp : Prob p)
    (h : value v p ≤ energy u p + (1+k*p*(4*r+5))/(n:ℝ))
    (z : Plan n k) : value v p - value z p ≤
      energy u p - energy (draw z) p + budget n k r := by
  have t : (1+k*p*(4*r+5))/(n:ℝ) ≤ (1+(k:ℝ)*(4*r+5))/n := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hp.2 (by positivity : (0:ℝ)≤k*(4*(r:ℝ)+5))]
  have eq : budget n k r = (1+(k:ℝ)*(4*r+5))/n+1/(n:ℝ) := by unfold budget;ring
  linarith only [t,h,eq,grid_lower z hn hp]

theorem transfer (hr : k≤r*r) (hn : 2*r+1≤n) (ha : Prob a) (hb : Prob b) (hc : Prob c)
    (h : Pattern k a b c d) : Witness n k a b c d (2*budget n k r) := by
  obtain ⟨u,w,hu,hu',hw,l⟩ := h
  obtain ⟨v,hv,t,m⟩ := recovery hr hn hu.1
  obtain ⟨z,hz,_,f⟩ := recovery hr hn hw
  have N : 0<n := by omega
  have near (p : ℝ) (hp : Prob p) (best : Best u p) : Near v p (2*budget n k r) := by
    refine ⟨hv,?_⟩
    intro y hy
    linarith only [pair_bound N hp (m p hp) y,best.2 _ (drawn hy),
      show 0≤budget n k r by unfold budget;positivity]
  have T : k*b*(2*dist (draw v) u) ≤ k*b*(2*((2*(r:ℝ)+2)/n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t (by norm_num))
      (mul_nonneg (Nat.cast_nonneg k) hb.1)
  have g := move u (draw v) hb
  rw [dist_comm u] at g
  have cost : (1+k*b*(4*r+5))/(n:ℝ)+1/n+k*b*(2*((2*(r:ℝ)+2)/n))
      ≤ 2*budget n k r := by
    unfold budget
    have s : (1+k*b*(4*r+5))/(n:ℝ)+1/n+k*b*(2*((2*(r:ℝ)+2)/n)) =
        (2+k*b*(8*r+9))/n := by ring
    rw [s,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hb.2 (by positivity : (0:ℝ)≤k*(8*(r:ℝ)+9)),
      Nat.cast_nonneg (α:=ℝ) k]
  exact ⟨v,z,near a ha hu,near c hc hu',hz,by
    linarith only [T,g,cost,l,f b hb,grid_lower v N hb]⟩

theorem necessary {N : ℕ → ℕ} {ε A B C : ℕ → ℝ}
    (hn : Tendsto N atTop atTop) (he : Tendsto ε atTop (𝓝 0))
    (ha : ∀ j, Prob (A j)) (hb : ∀ j, Prob (B j)) (hc : ∀ j, Prob (C j))
    (ta : Tendsto A atTop (𝓝 a)) (tb : Tendsto B atTop (𝓝 b)) (tc : Tendsto C atTop (𝓝 c))
    (h : ∀ j, Witness (N j) k (A j) (B j) (C j) d (ε j)) : Pattern k a b c d := by
  choose x y hx hx' hy hgap using h
  obtain ⟨u,_,φ,hφ,tu⟩ := (compact_box k).tendsto_subseq (x:=fun j=>draw (x j))
    (fun j=>drawn (hx j).1)
  have q := hφ.tendsto_atTop
  have ma : Best u a := cluster (n:=N ∘ φ) (v:=fun j=>x (φ j)) (hn.comp q)
    (fun j=>ha (φ j)) (ta.comp q) (he.comp q) (fun j=>hx (φ j)) tu
  have mc : Best u c := cluster (n:=N ∘ φ) (v:=fun j=>x (φ j)) (hn.comp q)
    (fun j=>hc (φ j)) (tc.comp q) (he.comp q) (fun j=>hx' (φ j)) tu
  obtain ⟨w,hw,ψ,hψ,tw⟩ := (compact_box k).tendsto_subseq (x:=fun j=>draw (y (φ j)))
    (fun j=>drawn (hy (φ j)))
  refine ⟨u,w,ma,mc,hw,?_⟩
  let σ := φ ∘ ψ
  have r : Tendsto σ atTop atTop := q.comp hψ.tendsto_atTop
  have l := (cost_limit (n:=N ∘ σ) (v:=fun j=>y (σ j)) (hn.comp r)
    (fun j=>hb (σ j)) (tb.comp r) tw).add (tendsto_const_nhds (x:=d))
  have z := (cost_limit (n:=N ∘ σ) (v:=fun j=>x (σ j)) (hn.comp r)
    (fun j=>hb (σ j)) (tb.comp r) (tu.comp hψ.tendsto_atTop)).add (he.comp r)
  rw [add_zero] at z
  exact le_of_tendsto_of_tendsto l z (Eventually.of_forall fun j=>hgap (σ j))

theorem iff_limit (k : ℕ) (d : ℝ) (ha : Prob a) (hb : Prob b) (hc : Prob c) :
    Pattern k a b c d ↔ Asymptotic k a b c d := by
  constructor
  · intro h
    let N := fun j : ℕ=>j+(2*k+1)
    have t : Tendsto N atTop atTop := tendsto_atTop_mono (fun j=>Nat.le_add_right j _) tendsto_id
    refine ⟨N,fun j=>2*budget (N j) k k,t,?_,fun j=>by unfold budget;positivity,?_⟩
    · have g := (tendsto_const_nhds (x:=(2:ℝ))).mul
        (vanish t (tendsto_const_nhds (x:=(2+(k:ℝ)*(4*k+5)))))
      rw [mul_zero] at g
      exact g
    · exact fun j=>transfer (Nat.le_mul_self k) (show 2*k+1≤N j by unfold N;omega) ha hb hc h
  · rintro ⟨N,ε,hn,he,_,h⟩
    exact necessary hn he (fun _=>ha) (fun _=>hb) (fun _=>hc)
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds h
#print axioms transfer
#print axioms necessary
#print axioms iff_limit
end
end LimitPath
