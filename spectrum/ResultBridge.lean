import TransferBridge
import ExactBridge
import MatchBridge
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PathLaw
open Shortcuts Shortcuts.Spectrum Filter Topology

theorem exact_top : ExactTop := by
  intro n t f r hr e d g j v w i u
  have m := (f.top_eq hr e d v i).trans (f.top_eq hr g j w u).symm
  omega

theorem control : Control error := by
  intro n t f e d g j v a b w c h p hp hq cap win
  exact f.compare e d g j v a b w c h hp hq cap win

theorem graph_tracks {p : ℕ→ℝ} (hp : ∀ n, sizeCut≤n → Threshold n (p n)) (o : Bool) :
    Tracks (rows o) (shift o) (scaled p o) :=
  transfer_tracks control exact_top hp o

theorem graph_approx {n : ℕ} {t p ε : ℝ} (f : Frame n t) (hp : Threshold n p)
    {r : Branch} (hr : r∈table) (par : r.parity=(n:ℤ)%2)
    (hl : L r+ε≤t) (hu : t<H r-ε) (he : 0<ε)
    (hd : 100*(error/n)<ε) :
    |(n:ℝ)*p-F r t|<ε := transfer_bound control exact_top f hp hr par hl hu he hd

theorem graph_distribution {y : ℝ} (hy : y≠atom) :
    Tendsto (paired (scaled probability false) (scaled probability true) y) atTop (𝓝 (cdf y)) :=
  mixture (graph_tracks correct false) (graph_tracks correct true) hy

#print axioms exact_top
#print axioms control
#print axioms graph_approx
#print axioms graph_tracks
#print axioms graph_distribution
end PathLaw
