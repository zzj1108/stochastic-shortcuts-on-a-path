import Std
set_option maxHeartbeats 5000000
namespace P203
def tab : List (List Nat) := [[7, 76, 82, 90, 91, 104, 110], [0, 70, 80, 89, 94, 101, 105], [21, 61, 64, 89, 93, 98, 106], [14, 58, 69, 90, 92, 100, 109], [35, 60, 68, 73, 77, 103, 106], [28, 59, 65, 71, 79, 104, 109], [49, 60, 65, 74, 83, 87, 93], [42, 59, 68, 75, 80, 85, 95], [16, 26, 31, 39, 45, 53, 63], [20, 22, 30, 40, 47, 51, 56], [1, 7, 32, 41, 45, 51, 77], [2, 11, 28, 40, 43, 53, 70], [1, 9, 16, 22, 46, 55, 91], [0, 11, 19, 27, 47, 52, 84], [1, 11, 14, 26, 30, 36, 105], [2, 7, 20, 24, 34, 38, 98]]
def nbr (v : Nat) := tab[v/7]!.map (fun w => w/7*7+(w%7+v%7)%7)
def row (v : Nat) := v/7%8
def col (v : Nat) := (row v) ^^^ (v/56)
def closedN (v : Nat) := v::nbr v
def ball (v : Nat) := ((closedN v).flatMap closedN).eraseDups
def test (i : Nat) :=
 let v := 7*i
 let l := closedN v
 l.length == 8 && (l.map row).eraseDups.length == 8 &&
 (l.map col).eraseDups.length == 8 && (ball v).length == 50 &&
 (nbr v).all (fun w => decide (w < 112) && (nbr w).contains v)
theorem covers : (List.range 16).all test = true := by decide +kernel
theorem connected : ((ball 0).flatMap closedN).eraseDups.length = 112 := by decide +kernel
#print axioms covers
#print axioms connected
end P203
