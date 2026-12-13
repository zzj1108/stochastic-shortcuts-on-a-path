import AppendixSpec
import Appendix.Row04
import Appendix.Row05
import Appendix.Row06
import Appendix.Row07
import Appendix.Row08
import Appendix.Row09
import Appendix.Row10
import Appendix.Row11
import Appendix.Row12
import Appendix.Row13
import Appendix.Row14
import Appendix.Row15
import Appendix.Row16
import Appendix.Row17
import Appendix.Row18
import Appendix.Row19
import Appendix.Row20
import Appendix.Row21
import Appendix.Row22
import Appendix.Row23
import Appendix.Row24
import Appendix.Row25
import Appendix.Row26
import Appendix.Row27
import Appendix.Row28
import Appendix.Row29
import Appendix.Row30
import Appendix.Row31
import Appendix.Row32
import Appendix.Row33
import Appendix.Row34
import Appendix.Row35
import Appendix.Row36
import Appendix.Row37
import Appendix.Row38
import Appendix.Row39
import Appendix.Row40
import Appendix.Row41
import Appendix.Row42
import Appendix.Row43
import Appendix.Row44
import Appendix.Row45
import Appendix.Row46
import Appendix.Row47
import Appendix.Row48
import Appendix.Row49
import Appendix.Row50
import Appendix.Row51
import Appendix.Row52
import Appendix.Row53
import Appendix.Row54
import Appendix.Row55
import Appendix.Row56
import Appendix.Row57
import Appendix.Row58
import Appendix.Row59
import Appendix.Row60
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Shortcuts.Appendix
open Cert

def label {n : Nat} (e : Chord n) : String := toString (e.1.val+1)++"-"++toString (e.2.val+1)
def layout {n : Nat} (e f : Chord n) := label e++"+"++label f
def fixedLine (n : Nat) (e f : Chord n) (s t : Nat) :=
  String.intercalate "," [toString n,toString s,toString t,layout e f,"","","","",""]
def crossingLine (n : Nat) (e f g h : Chord n) (s t u v a b : Nat) :=
  String.intercalate "," [toString n,toString s,toString t,layout e f,toString u,toString v,layout g h,toString a,toString b]

inductive Certified : String → Prop
  | fixed {n e f s t} (r : ConstantRow n e f s t) : Certified (fixedLine n e f s t)
  | crossing {n e f g h s t u v a b} (r : CrossingRow n e f g h s t u v a b) :
      Certified (crossingLine n e f g h s t u v a b)
structure Line where
  text : String
  proof : Certified text
def constantEntry {n e f s t} (r : ConstantRow n e f s t) : Line := ⟨_,.fixed r⟩
def crossingEntry {n e f g h s t u v a b} (r : CrossingRow n e f g h s t u v a b) : Line :=
  ⟨_,.crossing r⟩
def certifiedLines : List Line := [
  constantEntry N4.result,
  constantEntry N5.result,
  constantEntry N6.result,
  crossingEntry N7.result,
  crossingEntry N8.result,
  crossingEntry N9.result,
  crossingEntry N10.result,
  crossingEntry N11.result,
  crossingEntry N12.result,
  crossingEntry N13.result,
  crossingEntry N14.result,
  crossingEntry N15.result,
  crossingEntry N16.result,
  crossingEntry N17.result,
  crossingEntry N18.result,
  crossingEntry N19.result,
  crossingEntry N20.result,
  crossingEntry N21.result,
  crossingEntry N22.result,
  crossingEntry N23.result,
  crossingEntry N24.result,
  crossingEntry N25.result,
  crossingEntry N26.result,
  crossingEntry N27.result,
  crossingEntry N28.result,
  crossingEntry N29.result,
  crossingEntry N30.result,
  crossingEntry N31.result,
  crossingEntry N32.result,
  crossingEntry N33.result,
  crossingEntry N34.result,
  crossingEntry N35.result,
  crossingEntry N36.result,
  crossingEntry N37.result,
  crossingEntry N38.result,
  crossingEntry N39.result,
  crossingEntry N40.result,
  crossingEntry N41.result,
  crossingEntry N42.result,
  crossingEntry N43.result,
  crossingEntry N44.result,
  crossingEntry N45.result,
  crossingEntry N46.result,
  crossingEntry N47.result,
  crossingEntry N48.result,
  crossingEntry N49.result,
  crossingEntry N50.result,
  crossingEntry N51.result,
  crossingEntry N52.result,
  crossingEntry N53.result,
  crossingEntry N54.result,
  crossingEntry N55.result,
  crossingEntry N56.result,
  crossingEntry N57.result,
  crossingEntry N58.result,
  crossingEntry N59.result,
  crossingEntry N60.result]

def csvText : String := include_str "../thresholds.csv"
def header := "n,S0,T0,initial,S1,T1,challenger,numerator,denominator"
def csvBody (rows : List String) := String.intercalate "\r\n" (header::rows) ++ "\r\n"
theorem exact_csv : csvText=csvBody (certifiedLines.map Line.text) := by decide +kernel
theorem all_57 : ∃ rows : List String, csvText=csvBody rows ∧ rows.length=57 ∧
    ∀ s∈rows, Certified s := by
  refine ⟨certifiedLines.map Line.text,exact_csv,by decide,?_⟩
  intro s h
  obtain ⟨x,_,eq⟩:=List.mem_map.mp h
  rw [←eq];exact x.proof

#print axioms exact_csv
#print axioms all_57
end Shortcuts.Appendix
