import Roots
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Packed
noncomputable section

def diagram (v : P) (x : ℝ) : Prop :=
  (v = V0 ∧ x≤r0) ∨
  (v = V1 ∧ r0≤x ∧ x≤r1) ∨
  (v = V2 ∧ r1≤x ∧ x≤r2) ∨
  (v = V3 ∧ r2≤x ∧ x≤r3) ∨
  (v = V4 ∧ r3≤x ∧ x≤r4) ∨
  (v = V5 ∧ r4≤x ∧ x≤r5) ∨
  (v = V6 ∧ r5≤x ∧ x≤r6) ∨
  (v = V7 ∧ r6≤x ∧ x≤r7) ∨
  (v = V8 ∧ r7≤x ∧ x≤r8 ∧ (x≤lo ∨ hi≤x)) ∨
  (v = V9 ∧ lo≤x ∧ x≤hi) ∨
  (v = V10 ∧ r8≤x ∧ x≤r10) ∨
  (v = V11 ∧ r10≤x ∧ x≤r11) ∨
  (v = V12 ∧ r11≤x)

theorem phase_odds (hull : Hull 26 H26) (v : P) {x : ℝ} (hx : 0<x) :
    top 26 v x ↔ diagram v x := by
  rw [hull.iff_top hx]
  change (v ∈ [V0,V1,V2,V3,V4,V5,V6,V7,V8,V9,V10,V11,V12] ∧ ∀ w ∈ [V0,V1,V2,V3,V4,V5,V6,V7,V8,V9,V10,V11,V12], val w x ≤ val v x) ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s10,s11⟩ := brackets
  have left : r7 < lo := s7.2.trans middle.1
  have right : hi < r8 := middle.2.2.2.trans s8.1
  have t0 : r0<r1 := s0.2.trans s1.1
  have t1 : r1<r2 := s1.2.trans s2.1
  have t2 : r2<r3 := s2.2.trans s3.1
  have t3 : r3<r4 := s3.2.trans s4.1
  have t4 : r4<r5 := s4.2.trans s5.1
  have t5 : r5<r6 := s5.2.trans s6.1
  have t6 : r6<r7 := s6.2.trans s7.1
  have t7 : r7<r8 := left.trans ((middle.2.1.trans middle.2.2.1).trans right)
  have t8 : r8<r10 := s8.2.trans s10.1
  have t10 : r10<r11 := s10.2.trans s11.1
  have c0 := compare0 hx
  have c1 := compare1 hx
  have c2 := compare2 hx
  have c3 := compare3 hx
  have c4 := compare4 hx
  have c5 := compare5 hx
  have c6 := compare6 hx
  have c7 := compare7 hx
  have c8 := compare8 hx
  have c10 := compare10 hx
  have c11 := compare11 hx
  have mid := crossing x
  unfold diagram
  constructor
  · rintro ⟨mem,h⟩
    have v0 := h V0 (by simp)
    have v1 := h V1 (by simp)
    have v2 := h V2 (by simp)
    have v3 := h V3 (by simp)
    have v4 := h V4 (by simp)
    have v5 := h V5 (by simp)
    have v6 := h V6 (by simp)
    have v7 := h V7 (by simp)
    have v8 := h V8 (by simp)
    have v9 := h V9 (by simp)
    have v10 := h V10 (by simp)
    have v11 := h V11 (by simp)
    have v12 := h V12 (by simp)
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (Or.inl ⟨rfl,c0.1.mp v1⟩)
    · exact (Or.inr (Or.inl ⟨rfl,c0.2.mp v0,c1.1.mp v2⟩))
    · exact (Or.inr (Or.inr (Or.inl ⟨rfl,c1.2.mp v1,c2.1.mp v3⟩)))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,c2.2.mp v2,c3.1.mp v4⟩))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,c3.2.mp v3,c4.1.mp v5⟩)))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,c4.2.mp v4,c5.1.mp v6⟩))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,c5.2.mp v5,c6.1.mp v7⟩)))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,c6.2.mp v6,c7.1.mp v8⟩))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,c7.2.mp v7,c8.1.mp v10,mid.1.mp v9⟩)))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,mid.2.mp v8⟩))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,c8.2.mp v8,c10.1.mp v11⟩)))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,c10.2.mp v10,c11.1.mp v12⟩))))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,c11.2.mp v11⟩))))))))))))
  · rintro (⟨rfl,u⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l,u,w⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l⟩)
    · refine ⟨by simp,?_⟩
      have a0 : x≤r0 := u
      have k1 := (c0.1.mpr a0)
      have a1 : x≤r1 := a0.trans t0.le
      have k2 := (c1.1.mpr a1).trans k1
      have a2 : x≤r2 := a1.trans t1.le
      have k3 := (c2.1.mpr a2).trans k2
      have a3 : x≤r3 := a2.trans t2.le
      have k4 := (c3.1.mpr a3).trans k3
      have a4 : x≤r4 := a3.trans t3.le
      have k5 := (c4.1.mpr a4).trans k4
      have a5 : x≤r5 := a4.trans t4.le
      have k6 := (c5.1.mpr a5).trans k5
      have a6 : x≤r6 := a5.trans t5.le
      have k7 := (c6.1.mpr a6).trans k6
      have a7 : x≤r7 := a6.trans t6.le
      have k8 := (c7.1.mpr a7).trans k7
      have a8 : x≤r8 := a7.trans t7.le
      have k10 := (c8.1.mpr a8).trans k8
      have a10 : x≤r10 := a8.trans t8.le
      have k11 := (c10.1.mpr a10).trans k10
      have a11 : x≤r11 := a10.trans t10.le
      have k12 := (c11.1.mpr a11).trans k11
      have k9 := (mid.1.mpr (Or.inl (a7.trans left.le))).trans k8
      rintro w' (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact le_rfl
      · exact k1
      · exact k2
      · exact k3
      · exact k4
      · exact k5
      · exact k6
      · exact k7
      · exact k8
      · exact k9
      · exact k10
      · exact k11
      · exact k12
    · refine ⟨by simp,?_⟩
      have a0 : r0≤x := l
      have k0 := (c0.2.mpr a0)
      have a1 : x≤r1 := u
      have k2 := (c1.1.mpr a1)
      have a2 : x≤r2 := a1.trans t1.le
      have k3 := (c2.1.mpr a2).trans k2
      have a3 : x≤r3 := a2.trans t2.le
      have k4 := (c3.1.mpr a3).trans k3
      have a4 : x≤r4 := a3.trans t3.le
      have k5 := (c4.1.mpr a4).trans k4
      have a5 : x≤r5 := a4.trans t4.le
      have k6 := (c5.1.mpr a5).trans k5
      have a6 : x≤r6 := a5.trans t5.le
      have k7 := (c6.1.mpr a6).trans k6
      have a7 : x≤r7 := a6.trans t6.le
      have k8 := (c7.1.mpr a7).trans k7
      have a8 : x≤r8 := a7.trans t7.le
      have k10 := (c8.1.mpr a8).trans k8
      have a10 : x≤r10 := a8.trans t8.le
      have k11 := (c10.1.mpr a10).trans k10
      have a11 : x≤r11 := a10.trans t10.le
      have k12 := (c11.1.mpr a11).trans k11
      have k9 := (mid.1.mpr (Or.inl (a7.trans left.le))).trans k8
      rintro w' (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0
      · exact le_rfl
      · exact k2
      · exact k3
      · exact k4
      · exact k5
      · exact k6
      · exact k7
      · exact k8
      · exact k9
      · exact k10
      · exact k11
      · exact k12
    · refine ⟨by simp,?_⟩
      have a1 : r1≤x := l
      have k1 := (c1.2.mpr a1)
      have a0 : r0≤x := t0.le.trans a1
      have k0 := (c0.2.mpr a0).trans k1
      have a2 : x≤r2 := u
      have k3 := (c2.1.mpr a2)
      have a3 : x≤r3 := a2.trans t2.le
      have k4 := (c3.1.mpr a3).trans k3
      have a4 : x≤r4 := a3.trans t3.le
      have k5 := (c4.1.mpr a4).trans k4
      have a5 : x≤r5 := a4.trans t4.le
      have k6 := (c5.1.mpr a5).trans k5
      have a6 : x≤r6 := a5.trans t5.le
      have k7 := (c6.1.mpr a6).trans k6
      have a7 : x≤r7 := a6.trans t6.le
      have k8 := (c7.1.mpr a7).trans k7
      have a8 : x≤r8 := a7.trans t7.le
      have k10 := (c8.1.mpr a8).trans k8
      have a10 : x≤r10 := a8.trans t8.le
      have k11 := (c10.1.mpr a10).trans k10
      have a11 : x≤r11 := a10.trans t10.le
      have k12 := (c11.1.mpr a11).trans k11
      have k9 := (mid.1.mpr (Or.inl (a7.trans left.le))).trans k8
      rintro w' (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0
      · exact k1
      · exact le_rfl
      · exact k3
      · exact k4
      · exact k5
      · exact k6
      · exact k7
      · exact k8
      · exact k9
      · exact k10
      · exact k11
      · exact k12
    · refine ⟨by simp,?_⟩
      have a2 : r2≤x := l
      have k2 := (c2.2.mpr a2)
      have a1 : r1≤x := t1.le.trans a2
      have k1 := (c1.2.mpr a1).trans k2
      have a0 : r0≤x := t0.le.trans a1
      have k0 := (c0.2.mpr a0).trans k1
      have a3 : x≤r3 := u
      have k4 := (c3.1.mpr a3)
      have a4 : x≤r4 := a3.trans t3.le
      have k5 := (c4.1.mpr a4).trans k4
      have a5 : x≤r5 := a4.trans t4.le
      have k6 := (c5.1.mpr a5).trans k5
      have a6 : x≤r6 := a5.trans t5.le
      have k7 := (c6.1.mpr a6).trans k6
      have a7 : x≤r7 := a6.trans t6.le
      have k8 := (c7.1.mpr a7).trans k7
      have a8 : x≤r8 := a7.trans t7.le
      have k10 := (c8.1.mpr a8).trans k8
      have a10 : x≤r10 := a8.trans t8.le
      have k11 := (c10.1.mpr a10).trans k10
      have a11 : x≤r11 := a10.trans t10.le
      have k12 := (c11.1.mpr a11).trans k11
      have k9 := (mid.1.mpr (Or.inl (a7.trans left.le))).trans k8
      rintro w' (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0
      · exact k1
      · exact k2
      · exact le_rfl
      · exact k4
      · exact k5
      · exact k6
      · exact k7
      · exact k8
      · exact k9
      · exact k10
      · exact k11
      · exact k12
    · refine ⟨by simp,?_⟩
      have a3 : r3≤x := l
      have k3 := (c3.2.mpr a3)
      have a2 : r2≤x := t2.le.trans a3
      have k2 := (c2.2.mpr a2).trans k3
      have a1 : r1≤x := t1.le.trans a2
      have k1 := (c1.2.mpr a1).trans k2
      have a0 : r0≤x := t0.le.trans a1
      have k0 := (c0.2.mpr a0).trans k1
      have a4 : x≤r4 := u
      have k5 := (c4.1.mpr a4)
      have a5 : x≤r5 := a4.trans t4.le
      have k6 := (c5.1.mpr a5).trans k5
      have a6 : x≤r6 := a5.trans t5.le
      have k7 := (c6.1.mpr a6).trans k6
      have a7 : x≤r7 := a6.trans t6.le
      have k8 := (c7.1.mpr a7).trans k7
      have a8 : x≤r8 := a7.trans t7.le
      have k10 := (c8.1.mpr a8).trans k8
      have a10 : x≤r10 := a8.trans t8.le
      have k11 := (c10.1.mpr a10).trans k10
      have a11 : x≤r11 := a10.trans t10.le
      have k12 := (c11.1.mpr a11).trans k11
      have k9 := (mid.1.mpr (Or.inl (a7.trans left.le))).trans k8
      rintro w' (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0
      · exact k1
      · exact k2
      · exact k3
      · exact le_rfl
      · exact k5
      · exact k6
      · exact k7
      · exact k8
      · exact k9
      · exact k10
      · exact k11
      · exact k12
    · refine ⟨by simp,?_⟩
      have a4 : r4≤x := l
      have k4 := (c4.2.mpr a4)
      have a3 : r3≤x := t3.le.trans a4
      have k3 := (c3.2.mpr a3).trans k4
      have a2 : r2≤x := t2.le.trans a3
      have k2 := (c2.2.mpr a2).trans k3
      have a1 : r1≤x := t1.le.trans a2
      have k1 := (c1.2.mpr a1).trans k2
      have a0 : r0≤x := t0.le.trans a1
      have k0 := (c0.2.mpr a0).trans k1
      have a5 : x≤r5 := u
      have k6 := (c5.1.mpr a5)
      have a6 : x≤r6 := a5.trans t5.le
      have k7 := (c6.1.mpr a6).trans k6
      have a7 : x≤r7 := a6.trans t6.le
      have k8 := (c7.1.mpr a7).trans k7
      have a8 : x≤r8 := a7.trans t7.le
      have k10 := (c8.1.mpr a8).trans k8
      have a10 : x≤r10 := a8.trans t8.le
      have k11 := (c10.1.mpr a10).trans k10
      have a11 : x≤r11 := a10.trans t10.le
      have k12 := (c11.1.mpr a11).trans k11
      have k9 := (mid.1.mpr (Or.inl (a7.trans left.le))).trans k8
      rintro w' (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0
      · exact k1
      · exact k2
      · exact k3
      · exact k4
      · exact le_rfl
      · exact k6
      · exact k7
      · exact k8
      · exact k9
      · exact k10
      · exact k11
      · exact k12
    · refine ⟨by simp,?_⟩
      have a5 : r5≤x := l
      have k5 := (c5.2.mpr a5)
      have a4 : r4≤x := t4.le.trans a5
      have k4 := (c4.2.mpr a4).trans k5
      have a3 : r3≤x := t3.le.trans a4
      have k3 := (c3.2.mpr a3).trans k4
      have a2 : r2≤x := t2.le.trans a3
      have k2 := (c2.2.mpr a2).trans k3
      have a1 : r1≤x := t1.le.trans a2
      have k1 := (c1.2.mpr a1).trans k2
      have a0 : r0≤x := t0.le.trans a1
      have k0 := (c0.2.mpr a0).trans k1
      have a6 : x≤r6 := u
      have k7 := (c6.1.mpr a6)
      have a7 : x≤r7 := a6.trans t6.le
      have k8 := (c7.1.mpr a7).trans k7
      have a8 : x≤r8 := a7.trans t7.le
      have k10 := (c8.1.mpr a8).trans k8
      have a10 : x≤r10 := a8.trans t8.le
      have k11 := (c10.1.mpr a10).trans k10
      have a11 : x≤r11 := a10.trans t10.le
      have k12 := (c11.1.mpr a11).trans k11
      have k9 := (mid.1.mpr (Or.inl (a7.trans left.le))).trans k8
      rintro w' (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0
      · exact k1
      · exact k2
      · exact k3
      · exact k4
      · exact k5
      · exact le_rfl
      · exact k7
      · exact k8
      · exact k9
      · exact k10
      · exact k11
      · exact k12
    · refine ⟨by simp,?_⟩
      have a6 : r6≤x := l
      have k6 := (c6.2.mpr a6)
      have a5 : r5≤x := t5.le.trans a6
      have k5 := (c5.2.mpr a5).trans k6
      have a4 : r4≤x := t4.le.trans a5
      have k4 := (c4.2.mpr a4).trans k5
      have a3 : r3≤x := t3.le.trans a4
      have k3 := (c3.2.mpr a3).trans k4
      have a2 : r2≤x := t2.le.trans a3
      have k2 := (c2.2.mpr a2).trans k3
      have a1 : r1≤x := t1.le.trans a2
      have k1 := (c1.2.mpr a1).trans k2
      have a0 : r0≤x := t0.le.trans a1
      have k0 := (c0.2.mpr a0).trans k1
      have a7 : x≤r7 := u
      have k8 := (c7.1.mpr a7)
      have a8 : x≤r8 := a7.trans t7.le
      have k10 := (c8.1.mpr a8).trans k8
      have a10 : x≤r10 := a8.trans t8.le
      have k11 := (c10.1.mpr a10).trans k10
      have a11 : x≤r11 := a10.trans t10.le
      have k12 := (c11.1.mpr a11).trans k11
      have k9 := (mid.1.mpr (Or.inl (a7.trans left.le))).trans k8
      rintro w' (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0
      · exact k1
      · exact k2
      · exact k3
      · exact k4
      · exact k5
      · exact k6
      · exact le_rfl
      · exact k8
      · exact k9
      · exact k10
      · exact k11
      · exact k12
    · refine ⟨by simp,?_⟩
      have a7 : r7≤x := l
      have k7 := (c7.2.mpr a7)
      have a6 : r6≤x := t6.le.trans a7
      have k6 := (c6.2.mpr a6).trans k7
      have a5 : r5≤x := t5.le.trans a6
      have k5 := (c5.2.mpr a5).trans k6
      have a4 : r4≤x := t4.le.trans a5
      have k4 := (c4.2.mpr a4).trans k5
      have a3 : r3≤x := t3.le.trans a4
      have k3 := (c3.2.mpr a3).trans k4
      have a2 : r2≤x := t2.le.trans a3
      have k2 := (c2.2.mpr a2).trans k3
      have a1 : r1≤x := t1.le.trans a2
      have k1 := (c1.2.mpr a1).trans k2
      have a0 : r0≤x := t0.le.trans a1
      have k0 := (c0.2.mpr a0).trans k1
      have a8 : x≤r8 := u
      have k10 := (c8.1.mpr a8)
      have a10 : x≤r10 := a8.trans t8.le
      have k11 := (c10.1.mpr a10).trans k10
      have a11 : x≤r11 := a10.trans t10.le
      have k12 := (c11.1.mpr a11).trans k11
      have k9 := mid.1.mpr w
      rintro w' (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0
      · exact k1
      · exact k2
      · exact k3
      · exact k4
      · exact k5
      · exact k6
      · exact k7
      · exact le_rfl
      · exact k9
      · exact k10
      · exact k11
      · exact k12
    · refine ⟨by simp,?_⟩
      have ll := left.le.trans l
      have uu := u.trans right.le
      have k8 := mid.2.mpr ⟨l,u⟩
      have a7 : r7≤x := ll
      have k7 := (c7.2.mpr a7).trans k8
      have a6 : r6≤x := t6.le.trans a7
      have k6 := (c6.2.mpr a6).trans k7
      have a5 : r5≤x := t5.le.trans a6
      have k5 := (c5.2.mpr a5).trans k6
      have a4 : r4≤x := t4.le.trans a5
      have k4 := (c4.2.mpr a4).trans k5
      have a3 : r3≤x := t3.le.trans a4
      have k3 := (c3.2.mpr a3).trans k4
      have a2 : r2≤x := t2.le.trans a3
      have k2 := (c2.2.mpr a2).trans k3
      have a1 : r1≤x := t1.le.trans a2
      have k1 := (c1.2.mpr a1).trans k2
      have a0 : r0≤x := t0.le.trans a1
      have k0 := (c0.2.mpr a0).trans k1
      have a8 : x≤r8 := uu
      have k10 := (c8.1.mpr a8).trans k8
      have a10 : x≤r10 := a8.trans t8.le
      have k11 := (c10.1.mpr a10).trans k10
      have a11 : x≤r11 := a10.trans t10.le
      have k12 := (c11.1.mpr a11).trans k11
      rintro w' (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0
      · exact k1
      · exact k2
      · exact k3
      · exact k4
      · exact k5
      · exact k6
      · exact k7
      · exact k8
      · exact le_rfl
      · exact k10
      · exact k11
      · exact k12
    · refine ⟨by simp,?_⟩
      have a8 : r8≤x := l
      have k8 := (c8.2.mpr a8)
      have a7 : r7≤x := t7.le.trans a8
      have k7 := (c7.2.mpr a7).trans k8
      have a6 : r6≤x := t6.le.trans a7
      have k6 := (c6.2.mpr a6).trans k7
      have a5 : r5≤x := t5.le.trans a6
      have k5 := (c5.2.mpr a5).trans k6
      have a4 : r4≤x := t4.le.trans a5
      have k4 := (c4.2.mpr a4).trans k5
      have a3 : r3≤x := t3.le.trans a4
      have k3 := (c3.2.mpr a3).trans k4
      have a2 : r2≤x := t2.le.trans a3
      have k2 := (c2.2.mpr a2).trans k3
      have a1 : r1≤x := t1.le.trans a2
      have k1 := (c1.2.mpr a1).trans k2
      have a0 : r0≤x := t0.le.trans a1
      have k0 := (c0.2.mpr a0).trans k1
      have a10 : x≤r10 := u
      have k11 := (c10.1.mpr a10)
      have a11 : x≤r11 := a10.trans t10.le
      have k12 := (c11.1.mpr a11).trans k11
      have k9 := (mid.1.mpr (Or.inr (right.le.trans a8))).trans k8
      rintro w' (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0
      · exact k1
      · exact k2
      · exact k3
      · exact k4
      · exact k5
      · exact k6
      · exact k7
      · exact k8
      · exact k9
      · exact le_rfl
      · exact k11
      · exact k12
    · refine ⟨by simp,?_⟩
      have a10 : r10≤x := l
      have k10 := (c10.2.mpr a10)
      have a8 : r8≤x := t8.le.trans a10
      have k8 := (c8.2.mpr a8).trans k10
      have a7 : r7≤x := t7.le.trans a8
      have k7 := (c7.2.mpr a7).trans k8
      have a6 : r6≤x := t6.le.trans a7
      have k6 := (c6.2.mpr a6).trans k7
      have a5 : r5≤x := t5.le.trans a6
      have k5 := (c5.2.mpr a5).trans k6
      have a4 : r4≤x := t4.le.trans a5
      have k4 := (c4.2.mpr a4).trans k5
      have a3 : r3≤x := t3.le.trans a4
      have k3 := (c3.2.mpr a3).trans k4
      have a2 : r2≤x := t2.le.trans a3
      have k2 := (c2.2.mpr a2).trans k3
      have a1 : r1≤x := t1.le.trans a2
      have k1 := (c1.2.mpr a1).trans k2
      have a0 : r0≤x := t0.le.trans a1
      have k0 := (c0.2.mpr a0).trans k1
      have a11 : x≤r11 := u
      have k12 := (c11.1.mpr a11)
      have k9 := (mid.1.mpr (Or.inr (right.le.trans a8))).trans k8
      rintro w' (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0
      · exact k1
      · exact k2
      · exact k3
      · exact k4
      · exact k5
      · exact k6
      · exact k7
      · exact k8
      · exact k9
      · exact k10
      · exact le_rfl
      · exact k12
    · refine ⟨by simp,?_⟩
      have a11 : r11≤x := l
      have k11 := (c11.2.mpr a11)
      have a10 : r10≤x := t10.le.trans a11
      have k10 := (c10.2.mpr a10).trans k11
      have a8 : r8≤x := t8.le.trans a10
      have k8 := (c8.2.mpr a8).trans k10
      have a7 : r7≤x := t7.le.trans a8
      have k7 := (c7.2.mpr a7).trans k8
      have a6 : r6≤x := t6.le.trans a7
      have k6 := (c6.2.mpr a6).trans k7
      have a5 : r5≤x := t5.le.trans a6
      have k5 := (c5.2.mpr a5).trans k6
      have a4 : r4≤x := t4.le.trans a5
      have k4 := (c4.2.mpr a4).trans k5
      have a3 : r3≤x := t3.le.trans a4
      have k3 := (c3.2.mpr a3).trans k4
      have a2 : r2≤x := t2.le.trans a3
      have k2 := (c2.2.mpr a2).trans k3
      have a1 : r1≤x := t1.le.trans a2
      have k1 := (c1.2.mpr a1).trans k2
      have a0 : r0≤x := t0.le.trans a1
      have k0 := (c0.2.mpr a0).trans k1
      have k9 := (mid.1.mpr (Or.inr (right.le.trans a8))).trans k8
      rintro w' (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0
      · exact k1
      · exact k2
      · exact k3
      · exact k4
      · exact k5
      · exact k6
      · exact k7
      · exact k8
      · exact k9
      · exact k10
      · exact k11
      · exact le_rfl
theorem diagram_p (h : Hull 26 H26) {p : ℝ} (a : 0<p) (b : p<1) (v : P) :
    optimal 26 v p ↔ diagram v (odds p) :=
  (optimal_iff a b _ _).trans (phase_odds h _ (positive_odds a b))
#print axioms phase_odds
end
end Packed
