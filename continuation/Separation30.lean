import Alternative30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p q t c d : ℝ}

def hubPrice30 (p r : ℝ) := starC false r r (hub30 p) (low30 p) (mid30 p) (high30 p)

theorem race_gain30 (l : Window30 p) (r : Window30 q) (b : p<q)
    (o : OptimalB p c d) :
    17/5000*(q-p)<(hubPrice30 q q-braidC q q c d)-(hubPrice30 q p-braidC p p c d) := by
  have w:=window_range30 r
  have k:=order30 w
  have m:=hspeed30 r k (fun _ s=>hub_min30 w s)
  have n:=bspeed30 l o
  have h:=sub_pos.mpr b
  have j : q-p≤1/100000 := by
    obtain ⟨a,_⟩:=l
    obtain ⟨_,z⟩:=r
    unfold lowCut at a
    unfold highCut at z
    linarith
  have u:=mul_lt_mul_of_pos_left m h
  have v:=mul_lt_mul_of_pos_left n h
  have e:=mul_le_of_le_one_right (sq_nonneg (q-p)) (cap_h k)
  have g:=mul_le_of_le_one_right (sq_nonneg (q-p)) (cap_b o.1)
  unfold speedH30 at u
  unfold speedB30 at v
  unfold hubPrice30
  rw [hform _ _ _ _ q q,hform _ _ _ _ p p,bform _ _ q q,bform _ _ p p]
  linarith only [e,g,u,v,h,mul_le_mul_of_nonneg_left j h.le]

theorem before_gap30 (h : SwitchAt t) (w : Window30 p) (b : p<t) {u : Trio} (g : u∈wideSet) :
    energy (layout30 p) p + 7/10000*(t-p)<energy u p := by
  have l:=window_range30 w
  have r:=window_range30 (window_switch30 h)
  obtain ⟨⟨c,d⟩,o,_⟩:=unique_braid l.1 (by linarith [l.2])
  change OptimalB p c d at o
  have a:=race_gain30 w (window_switch30 h) b o
  have s:= (hub_tie30 h).2 (strip c d) (Or.inr ⟨_,_,o.1,rfl⟩)
  unfold layout30 at s
  rw [outer_cost (order30 r),(formula o.1 t).2] at s
  have e:=le_of_mul_le_mul_left (le_of_add_le_add_left s) r.1
  have k:=hub_min30 l (hub_mem30 r)
  unfold layout30 at k ⊢
  rw [outer_cost (order30 r)] at k
  apply lt_of_lt_of_le _ (braid_min30 l.1 o g)
  rw [(formula o.1 p).2]
  have j : 21/100≤p := by
    have z:=w.1
    unfold lowCut at z
    linarith
  unfold hubPrice30 at a
  linarith only [k,mul_lt_mul_of_pos_left a l.1,mul_le_mul_of_nonneg_left e l.1.le,
    mul_le_mul_of_nonneg_right j (sub_nonneg.mpr b.le),b]

theorem after_gap30 (h : SwitchAt t) (w : Window30 p) (b : t<p)
    (o : OptimalB p c d) {u : Trio} (g : u∈hubSet) :
    energy (strip c d) p + 7/10000*(p-t)<energy u p := by
  have l:=window_range30 (window_switch30 h)
  have r:=window_range30 w
  obtain ⟨⟨x,y⟩,f,_⟩:=unique_braid l.1 (by linarith [l.2])
  change OptimalB t x y at f
  have a:=race_gain30 (window_switch30 h) w b f
  have s:= (braid_tie30 h f).2 (layout30 p) (Or.inl (hub_mem30 r))
  unfold layout30 at s
  rw [outer_cost (order30 r),(formula f.1 t).2] at s
  have e:=le_of_mul_le_mul_left (le_of_add_le_add_left s) l.1
  have k:=braid_min30 r.1 o (u:=strip x y) ⟨_,_,f.1,rfl⟩
  rw [(formula f.1 p).2] at k
  apply lt_of_lt_of_le _ (hub_min30 r g)
  unfold layout30
  rw [outer_cost (order30 r)]
  have j : 21/100≤p := by
    have z:=w.1
    unfold lowCut at z
    linarith
  unfold hubPrice30 at a
  linarith only [k,mul_lt_mul_of_pos_left a r.1,mul_le_mul_of_nonneg_left e r.1.le,
    mul_le_mul_of_nonneg_right j (sub_nonneg.mpr b.le),b]

#print axioms race_gain30
#print axioms before_gap30
#print axioms after_gap30
end
end LimitPath
