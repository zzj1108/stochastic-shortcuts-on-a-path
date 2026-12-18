import Orient18
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

open Audit18
variable {a b c d : ℝ} {w u : Trio} {p : ℝ}
def Perm18 (u w : Trio) := ∃ i j k, Order3 i j k ∧ Matching u w i j k
def Orbit18 (u w : Trio) := Perm18 u w ∨ Perm18 u (flipped w)

theorem cost18 (h : Perm18 u w) (p : ℝ) : energy u p=energy w p := by
 obtain ⟨i,j,k,o,m⟩ := h
 obtain ⟨x,y,z⟩ := matched o m
 have q := expansion u p
 rw [x,y,z,← expansion w p] at q
 linarith only [q]

theorem valid18 (v : u∈box 3) (h : Perm18 u w) : w∈box 3 := by
 obtain ⟨i,j,k,o,x,y,z⟩ := h
 apply mem_of_valid
 intro l
 rcases cover3 i j k l o with e|e|e
 · rw [e,← x]; exact valid_of_mem v _
 · rw [e,← y]; exact valid_of_mem v _
 · rw [e,← z]; exact valid_of_mem v _

theorem permBest18 (b : Best u p) (h : Perm18 u w) : Best w p := by
 exact ⟨valid18 b.1 h,fun v hv=>by rw [← cost18 h];exact b.2 v hv⟩
theorem orbitBest18 (b : Best u p) (h : Orbit18 u w) : Best w p := by
 rcases h with e|e
 · exact permBest18 b e
 · have g := flip_best (permBest18 b e)
   have invol : flipped (flipped w)=w := by
     funext i
     simp [flipped,flipEdge]
   rwa [invol] at g

theorem tube18 (h : CoreBest16 a b c d) (v : w∈box 3) (q : energy w (1/4)≤cutoff) :
 ∃ i j k l x y : ℝ, zone16 i j k l x y ∧ Orbit18 (layout16 i j k l x y) w ∧
 energy (layout16 i j k l x y) (1/4)=energy w (1/4) ∧
 energy (braid a b c d) (1/4)+norm16 (i-a) (j-b) (k-c) (l-d)/48+
  3/4000*(|x-i|+|y-l|) ≤ energy w (1/4) := by
 rcases sublevel v q with ⟨r,s,t,o,i,j,k,l,x,y,g,m⟩|⟨r,s,t,o,i,j,k,l,x,y,g,m⟩
 · have e := cost18 (u:=layout16 i j k l x y) (w:=w) ⟨r,s,t,o,m⟩ (1/4)
   exact ⟨i,j,k,l,x,y,g,Or.inl ⟨r,s,t,o,m⟩,e,(sharp16 h g).trans e.le⟩
 · have e := (cost18 (u:=layout16 i j k l x y) (w:=flipped w) ⟨r,s,t,o,m⟩ (1/4)).trans (flip_energy w _)
   exact ⟨i,j,k,l,x,y,g,Or.inr ⟨r,s,t,o,m⟩,e,(sharp16 h g).trans e.le⟩

theorem margin18 : number16+6/10^11 < cutoff := by norm_num [number16,cutoff]
theorem classify18 (h : CoreBest16 a b c d) (v : w∈box 3)
 (q : energy w (1/4)≤energy (braid a b c d) (1/4)) : Orbit18 (braid a b c d) w := by
 have b := q.trans (bounds16 h).2
 obtain ⟨i,j,k,l,x,y,g,m,e,_⟩ := tube18 h v (by linarith only [margin18,b])
 obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := rigid16 h g (e.le.trans q)
 exact m

theorem best18 (h : CoreBest16 a b c d) : Best (braid a b c d) (1/4) := by
 refine ⟨(local16 h).1,fun w v=>?_⟩
 rcases le_total (energy (braid a b c d) (1/4)) (energy w (1/4)) with q|q
 · exact q
 rcases classify18 h v q with m|m
 · exact (cost18 m _).le
 · exact ((cost18 m _).trans (flip_energy w _)).le

theorem different18 (h : region16 a b c d) (g : Perm18 (braid a b c d) w) :
 ¬ Perm18 (braid a b c d) (flipped w) := by
 obtain ⟨i,j,k,_,_,y,_⟩ := g
 rintro ⟨r,s,t,o,x1,x2,x3⟩
 rw [braid1] at y
 have q : a≤(flipped w j).1 := by
   rcases cover3 r s t j o with e|e|e
   · rw [e,← x1,braid0]
   · rw [e,← x2,braid1]
   · rw [e,← x3,braid2]; exact (ordered16 h).2.1.le
 simp only [flipped,flipEdge,← y] at q
 simp only [region16,around16,abs_le] at h
 linarith

theorem global_quarter18 :
 ∃ a b c d : ℝ, CoreBest16 a b c d ∧ Locate16 a b c d ∧
 (0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<1 ∧ b-a<d-c) ∧
 Best (braid a b c d) (1/4) ∧
 (number16-1/(4*10^24)≤energy (braid a b c d) (1/4) ∧ energy (braid a b c d) (1/4)≤number16) ∧
 (∀ w : Trio, Best w (1/4) ↔ Orbit18 (braid a b c d) w) ∧
 (∀ w : Trio, Perm18 (braid a b c d) w → ¬ Perm18 (braid a b c d) (flipped w)) := by
 obtain ⟨a,b,c,d,h⟩ := core_exists16
 exact ⟨a,b,c,d,h,pinpoint16 h,ordered16 h.1,best18 h,bounds16 h,
   fun _=>⟨fun b=>classify18 h b.1 (b.2 _ (local16 h).1),orbitBest18 (best18 h)⟩,
   fun _=>different18 h.1⟩

#print axioms Audit18.Rep.sound
#print axioms Audit18.equal
#print axioms tube18
#print axioms classify18
#print axioms best18
#print axioms different18
#print axioms global_quarter18
end
end LimitPath
