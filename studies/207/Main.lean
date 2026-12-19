import Std
set_option maxHeartbeats 60000000
set_option maxRecDepth 6000
namespace P207
def tab : List (List Nat) := [[7, 76, 82, 90, 91, 104, 110], [0, 70, 80, 89, 94, 101, 105], [21, 61, 64, 89, 93, 98, 106], [14, 58, 69, 90, 92, 100, 109], [35, 60, 68, 73, 77, 103, 106], [28, 59, 65, 71, 79, 104, 109], [49, 60, 65, 74, 83, 87, 93], [42, 59, 68, 75, 80, 85, 95], [16, 26, 31, 39, 45, 53, 63], [20, 22, 30, 40, 47, 51, 56], [1, 7, 32, 41, 45, 51, 77], [2, 11, 28, 40, 43, 53, 70], [1, 9, 16, 22, 46, 55, 91], [0, 11, 19, 27, 47, 52, 84], [1, 11, 14, 26, 30, 36, 105], [2, 7, 20, 24, 34, 38, 98]]
def nbr (v : Nat) := tab[v/7]!.map (fun w => w/7*7+(w%7+v%7)%7)
def row (v : Nat) := v/7%8
def col (v : Nat) := (row v) ^^^ (v/56)
def closedN (v : Nat) := v::nbr v
def ball (v : Nat) := ((closedN v).flatMap closedN).eraseDups
def pt (i : Nat) := if i=7 then (0,1) else (1,i)
def contact (m : Nat × Nat × Nat × Nat) (n : Nat) : Bool :=
 let (a,b,c,d) := m
 let (r,s) := pt (row n)
 let (u,v) := pt ([0,1,4,5,2,3,6,7][col n]!)
 (u*(a*r+b*s)+v*(c*r+d*s))%7 == n%7*(u*r+v*s)%7
def options (x y n : Nat) :=
 ((List.range 48).map (fun i =>
   let a := (i+1)/7
   let c := (i+1)%7
   ((x+a)%7,(3*y+c)%7,(y+c)%7,(x+2*a+2*c)%7))).filter
   (fun m => !((closedN 0 ++ closedN n).any (contact m)))
theorem forced : options 3 1 96 = [(4,0,5,6)] ∧
    options 2 2 16 = [(5,1,4,5)] := by decide +kernel
theorem collision : ((4:Int)-5)*(6-5)-(0-1)*(5-4)=0 := by decide
#print axioms forced
#print axioms collision
end P207
