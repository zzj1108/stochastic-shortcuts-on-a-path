import CellNorm
import Gap
import Sides
set_option autoImplicit false
namespace Shortcuts.Cell

/-- The two possible solo losses for the central exchanges can never be seven.
This is a statement on the four-chord configuration, without a localization assumption. -/
theorem graph_gap_seven {n : Nat} (a b c d : Fin n) (h : a.val+4≤b.val)
    (hn : n=a.val+b.val+1) (hc : c.val=a.val+1) (hd : d.val=b.val-1) :
    let O := (a,b)
    let I := (c,d)
    let U := (a,d)
    let V := (c,b)
    (profile O U).solo ≠ (profile U V).solo+7 ∧
    (profile I U).solo ≠ (profile U V).solo+7 ∧
    (profile O I).solo ≠ (profile O U).solo+7 ∧
    (profile O I).solo ≠ (profile I U).solo+7 := by
  let m := (b.val-a.val)/2
  have hm : 2≤m := by dsimp [m];omega
  have sl (e f : Chord n) : (profile e f).solo=chordGain e+chordGain f := rfl
  dsimp only
  simp only [sl]
  rcases (show b.val=a.val+2*m+1 ∨ b.val=a.val+2*m by dsimp [m];omega) with u|u
  · have j := even_norms a b c d m hm u hn hc hd
    dsimp only at j
    have x := EndPell.no_seventh_level (2*(m:Int)-1) (2*(a.val:Int)+1)
    have y := EndPell.no_seventh_level (2*(m:Int)-1) (2*(a.val:Int)+3)
    omega
  · have j := odd_norms a b c d m hm u hn hc hd
    dsimp only at j
    have x := EndPell.no_seventh_level (2*(m:Int)-1) (2*(a.val:Int)+2)
    have y := EndPell.no_seventh_level (2*(m:Int)-3) (2*(a.val:Int)+2)
    omega

#print axioms graph_gap_seven
#check four_gains
#check even_norms
#check odd_norms
#check EndPell.reduce
#check EndPell.unique
#check EndPell.no_seventh_level
#check EndPell.first_six
#check graph_gap_seven
end Shortcuts.Cell
