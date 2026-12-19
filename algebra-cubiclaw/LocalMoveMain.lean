import LossMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
open scoped Classical
variable {L : Finset (Large G)} {i j k u v w : V}
variable (h : Moore G 57) (s : Family97 C x L) (t : L.card = 57)
variable (b : B ∈ L) (g : Arm107 C x B A)
variable {H J K M : Large G} {p q r a c : V}
local notation "μ" => mate128 C x L
variable {f : V → V} (pr : Ray128 x L B H q v f)
include h s t pr in
theorem star134 (br : B ∈ reg132 C x L) (hr : H ∈ reg132 C x L) (ga : Arm107 C x B A) (fh : Full115 C x H)
    (gk : Arm107 C x H K) (row : μ H K q = f (μ B A q))
    (pp : p ∈ block97 x B) (e : E ∈ L) (ff : Dir111 C x L E F p v) (ep : p ∈ E.pts) (ev : v ∈ E.pts) :
    μ H K (f p) = f (μ B A p) := by
  by_cases pq : p = q
  · subst p; rw [pr.fix,row]
  have b' := pr.left
  have hh := pr.right
  have be : B ≠ E := fun l => pr.vb (l.symm ▸ ev)
  have eh : E ≠ H := fun l => pr.vh (l ▸ ev)
  have mp := pr.maps p pp
  have pe : p ∈ block97 x E := mem_inter.mpr ⟨(mem_inter.mp pp).1,ep⟩
  have je : f p ∈ block97 x E := mem_inter.mpr ⟨(mem_inter.mp mp).1,project128 h s t pr pp e ep ev⟩
  have pj : p ≠ f p := by
    intro eq
    rw [←eq] at mp
    exact pq (same109 h s b' hh pr.ne pp mp pr.qb pr.qh)
  have jq : f p ≠ q := fun eq => pq (pr.inj pp pr.qb (eq.trans pr.fix.symm))
  let y := μ B A p
  have yp : y ∈ block97 x B := (mateDir128 h s t b' ga pp).atP
  have dy := mateDir128 h s t b' ga yp
  rw [show μ B A y = p from rev132 h s t b' ga br pp] at dy
  have fy := pr.maps y yp
  obtain ⟨U,u⟩ := realize115 h s t hh fh fy mp (fun eq => dy.diff h s (pr.inj yp pp eq))
  have ia := (mateDir128 h s t b' ga pr.qb).atP
  have zu := (mateDir128 h s t hh u.arm pr.qh).atP
  have da := mateDir128 h s t b' ga ia
  have du := mateDir128 h s t hh u.arm zu
  rw [rev132 h s t b' ga br pr.qb] at da
  rw [rev132 h s t hh u.arm hr pr.qh] at du
  obtain ⟨J,r,jy,jk,jv⟩ := pr.line y yp
  obtain ⟨M,m,mi,mz,mv⟩ := move125 h s t dy ff u je da du be eh pr.ne pj pq jq pr.vh r jy jk jv
  have eq := same109 h s hh m (fun i => pr.vh (i.symm ▸ mv)) zu
    (mem_inter.mpr ⟨(mem_inter.mp zu).1,mz⟩) (pr.maps _ ia)
    (mem_inter.mpr ⟨(mem_inter.mp (pr.maps _ ia)).1,project128 h s t pr ia m mi mv⟩)
  have dk := mateDir128 h s t hh gk pr.qh
  rw [row,←eq] at dk
  have uk := swap115 h s t u dk (mateDir128 h s t hh u.arm pr.qh) dk
  subst U
  rw [← value128 h s t u,rev132 h s t hh gk hr fy]

include h s t in
theorem compose134 {f g k : V → V} (a : Ray128 x L B H q v f)
    (c : Ray128 x L H J q v g) (d : Ray128 x L B J q v k)
    (bp : p ∈ block97 x B) : g (f p) = k p := by
  obtain ⟨D,m,dp,df,dv⟩ := a.line p bp
  have gm := c.maps _ (a.maps _ bp)
  have km := d.maps _ bp
  exact same109 h s c.right m (fun e => c.vh (e.symm ▸ dv))
    gm (mem_inter.mpr ⟨(mem_inter.mp gm).1,project128 h s t c (a.maps _ bp) m df dv⟩)
    km (mem_inter.mpr ⟨(mem_inter.mp km).1,project128 h s t d bp m dp dv⟩)

include h s t in
theorem back134 {f g : V → V} (a : Ray128 x L B H q v f)
    (c : Ray128 x L H B q v g) (bp : p ∈ block97 x B) : g (f p) = p := by
  obtain ⟨D,m,dp,df,dv⟩ := a.line p bp
  have gm := c.maps _ (a.maps _ bp)
  exact same109 h s c.right m (fun e => c.vh (e.symm ▸ dv))
    gm (mem_inter.mpr ⟨(mem_inter.mp gm).1,project128 h s t c (a.maps _ bp) m df dv⟩)
    bp (mem_inter.mpr ⟨(mem_inter.mp bp).1,dp⟩)
#print axioms star134
#print axioms compose134
#print axioms back134

end Shortcuts.Horizon.Trade
