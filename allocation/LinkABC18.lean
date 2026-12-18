import CertABC18
import Tube18
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Audit18
namespace CaseABC

theorem locate {a b c d e f : ℝ} {w : Trio} {i j k : Fin 3}
 (cut : energy w (1/4)≤cutoff) (ord : Order3 i j k) (o : Sorted a b c d e f)
 (e0 : w i=(a,d)) (e1 : w j=(b,e)) (e2 : w k=(c,f)) : Inside w := by
 let v := vec a b c d e f (min (b-a) (min (d-b) (e-d))) (min (c-a) (min (d-c) (f-d))) (min (c-b) (min (e-c) (f-e)))
 have co : Coords v a b c d e f := coords ..
 obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := id co
 obtain ⟨ha,ab,bc,cd,de,ef,hf,ornt⟩ := id o
 have v7 : v 7=min (b-a) (min (d-b) (e-d)) := rfl
 have v8 : v 8=min (c-a) (min (d-c) (f-d)) := rfl
 have v9 : v 9=min (c-b) (min (e-c) (f-e)) := rfl
 have hh : ∀ l∈forms, 0≤Lin.val v l := by
   simp only [forms,List.forall_mem_cons,dfV,Lin.val,h1,h2,h3,h4,h5,h6,h7,v7, v8, v9]
   refine ⟨ha,sub_nonneg.mpr ab,sub_nonneg.mpr bc,sub_nonneg.mpr cd,sub_nonneg.mpr de,
     sub_nonneg.mpr ef,sub_nonneg.mpr hf,?_,?_,?_,
     sub_nonneg.mpr (min_le_left _ _),
     sub_nonneg.mpr ((min_le_right _ _).trans (min_le_right _ _)),
     sub_nonneg.mpr ((min_le_right _ _).trans (min_le_left _ _)),
     sub_nonneg.mpr (min_le_left _ _),
     sub_nonneg.mpr ((min_le_right _ _).trans (min_le_right _ _)),
     sub_nonneg.mpr ((min_le_right _ _).trans (min_le_left _ _)),
     sub_nonneg.mpr (min_le_left _ _),
     sub_nonneg.mpr ((min_le_right _ _).trans (min_le_right _ _)),
     sub_nonneg.mpr ((min_le_right _ _).trans (min_le_left _ _)),sub_nonneg.mpr ornt,by simp⟩
   all_goals repeat' first | apply le_min | linarith only [ha,ab,bc,cd,de,ef,hf]
 have he : vanish.val v=0 := by
   unfold vanish
   rw [Cub.val,Cub.val]
   refine add_eq_zero_iff_eq_neg.mpr ?_
   have xx : ∀ x y z : ℝ, x=0 → y=0 → z=0 → x= -(y+z) := by intros; linarith
   apply xx
   · apply vanishX
     simp only [dfV,Lin.val,h1,h2,h3,h4,h5,h6,h7,v7]
   · apply vanishX
     simp only [dfV,Lin.val,h1,h2,h3,h4,h5,h6,h7,v8]
   · apply vanishX
     simp only [dfV,Lin.val,h1,h2,h3,h4,h5,h6,h7,v9]
 have good := check (v:=v) verified ha hh he
 have hs : singles.val v=12*S w := by
   rw [S_sum17 ord,e0,e1,e2,singles,Cub.val,Cub.val]
   rw [oneV h7,oneV h7,oneV h7]
   · simp only [h1,h2,h3,h4,h5,h6,h7]
     ring
   all_goals simp only [valid,h1,h2,h3,h4,h5,h6,h7]; repeat' first | constructor | linarith only [ha,ab,bc,cd,de,ef,hf]
 have ht : pairs.val v=12*T w := by
   rw [allT ord,e0,e1,e2,pairs,Cub.val,Cub.val]
   rw [crossV h7,crossV h7,crossV h7]
   simp only [dfV,Lin.val,h1,h2,h3,h4,h5,h6,h7,v7, v8, v9]
   rw [crossEq (a:=a) (b:=b) (c:=d) (d:=e) (by unfold Order16; repeat' first | constructor | linarith only [ha,ab,bc,cd,de,ef,hf]),
       crossEq (a:=a) (b:=c) (c:=d) (d:=f) (by unfold Order16; repeat' first | constructor | linarith only [ha,ab,bc,cd,de,ef,hf]),
       crossEq (a:=b) (b:=c) (c:=e) (d:=f) (by unfold Order16; repeat' first | constructor | linarith only [ha,ab,bc,cd,de,ef,hf])]
   ring
 have hu : fuseC.val v≤12*U w := by
   apply fuseV o
   intro n
   rcases cover3 i j k n ord with rfl|rfl|rfl <;> simp [e0,e1,e2]
 have bd := budget co good hs ht hu
 obtain ⟨na,nb,nc,nd,ne,nf⟩ := narrow bd cut
 refine ⟨i,j,k,by unfold Order3 at ord ⊢; omega,a,c,d,f,b,e,
   ⟨⟨na,nc,nd,nf⟩,nb,ne⟩,?_⟩
 unfold Matching
 rw [e0,e1,e2]
 exact ⟨rfl,rfl,rfl⟩
end CaseABC
end Audit18
end
end LimitPath
