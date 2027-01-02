import Coupled
set_option maxHeartbeats 5000000
namespace Equality909
open Star908 Capacity909 Repair908

-- Three classes of five original shifts. The tag classification and
-- incidence interpretation are supplied in the text and checked by enumeration.
theorem hasZero (errors main a b c d e f : Nat)
    (sum : 4*errors=main+a+b+c+d+e+f)
    (four : 68≤main)
    (two : 76≤a ∧ 76≤b ∧ 76≤c ∧ 76≤d ∧ 76≤e ∧ 76≤f) :
    131≤errors := by omega

theorem repeated (errors h i j r : Nat) (size : errors+h+i+j+r=280)
    (single : h≤22 ∧ i≤22 ∧ j≤22) (two : 76+2*r≤224) :
    140≤errors := by omega

theorem residual (heavy light : Nat)
    (outside : heavy+light+34=129) (twoPairs : light=38+38) :
    heavy=19 ∧ light=76 := by omega

-- Two complementary tests register 148 errors in total.
theorem excess (i j a b : Nat) (s : i+j=34) (t : a+b=148)
    (u : 56+i≤a) (v : 56+j≤b) (x : i%2=0) (y : a%4=0) :
    (a=56+i ∧ b=58+j) ∨ (a=58+i ∧ b=56+j) := by omega

theorem oneTriple (singles triples : Nat) (n : singles+triples=56)
    (e : singles+3*triples=58) : singles=55 ∧ triples=1 := by omega

-- A heavy error hits all four tests. A light one hits two. The
-- number of triple tests at this client is 0, 1 or 2.
theorem localShapes (h l t : Nat) (fit : h+l≤4) (spare : t≤2)
    (load : 4*h+2*l=4+2*t)
    (odd : h≤1) (mixed : h=1 → t≠1) :
    (t=0 ∧ h=1 ∧ l=0) ∨ (t=0 ∧ h=0 ∧ l=2) ∨
    (t=1 ∧ h=0 ∧ l=3) ∨ (t=2 ∧ h=1 ∧ l=2) ∨ (t=2 ∧ h=0 ∧ l=4) := by omega

theorem census (singles pairs a b c : Nat)
    (heavy : singles+b=19) (light : 2*pairs+3*a+2*b+4*c=76)
    (triples : a+2*b+2*c=2) :
    (singles=19 ∧ pairs=35 ∧ a=2 ∧ b=0 ∧ c=0) ∨
    (singles=18 ∧ pairs=37 ∧ a=0 ∧ b=1 ∧ c=0) ∨
    (singles=19 ∧ pairs=36 ∧ a=0 ∧ b=0 ∧ c=1) := by omega

def tags := [3,4,5,6,7]
def rows := [[22,5,15,5,9],[10,38,0,8,0],[6,6,30,6,8],[8,0,6,32,10],[10,7,5,5,29]]
def pred (j : Nat) := tags.map (scalar j)
def actual (j : Nat) := rows.map (fun row =>
  ((row.zip (pred j)).map fun z => z.1*z.2).sum)
def fees (j : Nat) := ((pred j).zip (actual j)).map fun z =>
  if z.1=1 then 56-z.2 else z.2
def ok (j : Nat) :=
  let x := pred j
  let y := actual j
  let t := fees j
  decide (2≤x.sum ∧ x.sum<5 ∧ y.sum=56*x.sum ∧ t.sum%4=0 ∧ 56≤t.sum) &&
    y.all (fun v => decide (v≤56 ∧ v%2=0 ∧ (x.sum=4 → 34≤v))) &&
    (x.zip t).all (fun z => decide (z.1=0 ∨ 56+z.2≤t.sum))

theorem exampleCounts : rows.map List.sum=[56,56,56,56,56] ∧
    ((List.range 5).map fun j => (rows.map (fun row => row[j]!)).sum)=[56,56,56,56,56] ∧
    ((List.range 7).map fun j => (fees (j+1)).sum)=[68,76,76,68,80,72,76] ∧
    ((List.range 7).map fun j => (fees (j+1)).sum).sum=4*129 ∧
    (List.range 7).all (fun j => ok (j+1))=true := by decide +kernel

end Equality909

#print axioms Equality909.hasZero
#print axioms Equality909.repeated
#print axioms Equality909.residual
#print axioms Equality909.excess
#print axioms Equality909.oneTriple
#print axioms Equality909.localShapes
#print axioms Equality909.census
#print axioms Equality909.exampleCounts
