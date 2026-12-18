import AxisMove
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p d : ℝ} {u v : Trio}

def Common (u : Trio) := (∀ i,(u i).1=(u 0).1) ∨ (∀ i,(u i).2=(u 0).2)

theorem axis_fee {e f : Edge} (h : e.1=f.1 ∨ e.2=f.2) : fee e f=0 := by
  have l : |dt e-dt f|=|dz e-dz f| := by
    rcases h with h|h
    · congr 1;unfold dt dz;rw [h];ring
    · rw [← abs_neg (dz e-dz f)]
      congr 1;unfold dt dz;rw [h];ring
  unfold fee
  rw [reduced,l,min_self,← add_mul,weight.1]
  ring

theorem common_fees (o : Common v) : fees v=0 := by
  have q (i j : Fin 3) : fee (v i) (v j)=0 := by
    apply axis_fee
    rcases o with h|h
    · exact Or.inl ((h i).trans (h j).symm)
    · exact Or.inr ((h i).trans (h j).symm)
  unfold fees;rw [q,q,q];ring

theorem distance_to_side (u : Trio) :
    min (sideSpread (fun i=>(u i).1)) (sideSpread (fun i=>(u i).2)) ≤ 50*fees u := by
  apply (three_pairs _ _).trans
  unfold fees
  linarith only [fee_side (u 0) (u 1),fee_side (u 0) (u 2),fee_side (u 1) (u 2)]

theorem spread_zero (a : Vec3) (i : Fin 3) : |a i-a 0|≤sideSpread a := by
  rw [abs_sub_comm]
  have h : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with rfl|rfl|rfl
  · rw [sub_self,abs_zero];exact (abs_nonneg _).trans (le_max_left ..)
  · exact le_max_left ..
  · exact (le_max_left ..).trans (le_max_right ..)

theorem flatten (u : Trio) : ∃ v, Common v ∧ Steps u v (50*fees u) := by
  rcases min_le_iff.mp (distance_to_side u) with h|h
  · refine ⟨fun i=>((u 0).1,(u i).2),Or.inl (fun _=>rfl),?_⟩
    intro i
    simp only [delta,sub_self,abs_zero,add_zero]
    exact (spread_zero (fun i=>(u i).1) i).trans h
  · refine ⟨fun i=>((u i).1,(u 0).2),Or.inr (fun _=>rfl),?_⟩
    intro i
    simp only [delta,sub_self,abs_zero,zero_add]
    exact (spread_zero (fun i=>(u i).2) i).trans h

theorem close_mem (hp : SmallP p) (h : ∀ i,radius (v i) ≤ 4*p) : CloseTo v p := by
  refine ⟨mem_of_valid (fun i=>?_),h⟩
  have z:=rad_end (h i)
  have a:=abs_le.mp z.1
  have b:=abs_le.mp z.2
  unfold valid
  exact ⟨by linarith [basic,hp.2],by linarith [basic,hp.2],by linarith [basic,hp.2]⟩

theorem projected_close (hp : Tiny p) (o : Best u p) (h : Steps u v (50*fees u)) :
    CloseTo v p := by
  apply close_mem hp.small
  intro i
  have t:=delta_tri (v i) (u i) anchor
  rw [delta_sym (v i) (u i)] at t
  change radius (v i) ≤ delta (u i) (v i)+radius (u i) at t
  linarith only [t,h i,hp.radius_bound o i,hp.fee_bound o,hp.1]

theorem force_zero (hp : Tiny p) (o : Best u p) (c : Common v) (h : Steps u v (50*fees u)) :
    fees u=0 := by
  have t:=compare_excess hp.small (hp.loc o) (projected_close hp o h) h o
  rw [decompose,decompose,common_fees c] at t
  have f:=fees_nn u
  have q : 0≤50*fees u:=by positivity
  obtain ⟨a,b,_⟩:=opt_errors hp.small o
  have m:=hp.1
  have x:=hp.rise (a:=spanV u) (b:=spanV v) q (hp.fee_bound o) a
    (fun i=> (coordinates _ _).1.trans (h i))
  have y:=hp.rise (a:=midV u) (b:=midV v) q (hp.fee_bound o) b
    (fun i=> (coordinates _ _).2.trans (h i))
  have j : 0≤aa := by linarith [param.1]
  have k : 0≤bb := by linarith [param.2.2.1]
  have g : 0≤p^2*fees u := by positivity
  apply le_antisymm _ f
  apply le_of_mul_le_mul_left _ (by positivity : 0<p^2)
  linarith only [t,mul_le_mul_of_nonneg_left x (mul_nonneg m.le j),
    mul_le_mul_of_nonneg_left y (mul_nonneg m.le k),
    mul_le_mul_of_nonneg_right param.2.1 g,mul_le_mul_of_nonneg_right param.2.2.2.1 g,
    mul_le_mul_of_nonneg_right hp.2 g,g]

theorem exact_hub (hp : Tiny p) (o : Best u p) : Common u := by
  obtain ⟨v,c,h⟩:=flatten u
  have g:=force_zero hp o c h
  have e : u=v := by
    funext i
    have t:=h i
    rw [g,mul_zero,delta] at t
    exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      (by linarith only [t,abs_nonneg ((u i).2-(v i).2)]) (abs_nonneg _))))
      (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      (by linarith only [t,abs_nonneg ((u i).1-(v i).1)]) (abs_nonneg _))))
  exact e.symm ▸ c
#print axioms flatten
#print axioms exact_hub
end
end LimitPath
