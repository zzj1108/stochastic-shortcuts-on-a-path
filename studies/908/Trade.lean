import Model
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
namespace Trade908
open T907

def rows : List (List Nat) := [[7, 8, 16, 10, 5, 33, 0, 1, 36, 37, 4, 12, 40, 41, 15, 43, 23, 45, 25, 20, 48, 22, 9, 17, 11, 26, 54, 55, 42, 2, 3, 32, 46, 6, 28, 49, 30, 38, 52, 53, 13, 35, 29, 44, 31, 18, 19, 34, 14, 50, 51, 24, 39, 47, 27, 21], [1, 2, 30, 4, 18, 19, 13, 8, 9, 23, 11, 5, 6, 7, 21, 22, 3, 24, 46, 26, 0, 15, 16, 10, 52, 12, 27, 14, 35, 36, 31, 38, 33, 47, 41, 29, 37, 51, 39, 40, 34, 28, 49, 50, 17, 32, 53, 20, 55, 43, 44, 45, 25, 54, 48, 42], [14, 29, 3, 17, 32, 6, 34, 35, 2, 10, 24, 39, 13, 0, 42, 16, 44, 18, 19, 47, 27, 8, 50, 51, 25, 53, 20, 21, 1, 43, 37, 4, 5, 40, 48, 36, 9, 31, 11, 12, 41, 7, 15, 30, 45, 52, 33, 54, 28, 22, 23, 38, 46, 26, 55, 49], [28, 15, 9, 31, 11, 12, 20, 21, 22, 3, 38, 25, 26, 27, 1, 2, 17, 4, 5, 6, 14, 49, 23, 24, 18, 19, 13, 7, 29, 30, 44, 45, 39, 34, 0, 8, 50, 10, 32, 33, 54, 55, 43, 16, 51, 46, 47, 48, 42, 36, 37, 52, 53, 40, 41, 35]]
def cycles : List (List (List Nat)) := [[[0, 7, 1, 8, 36, 30, 3, 10, 4, 5, 33, 6], [2, 16, 23, 17, 45, 18, 25, 26, 54, 27, 55, 21, 22, 9, 37, 38, 52, 39, 53, 47, 34, 28, 42, 29], [11, 12, 40, 13, 41, 35, 49, 50, 51, 24], [14, 15, 43, 44, 31, 32, 46, 19, 20, 48]], [[0, 1, 2, 30, 31, 38, 39, 40, 34, 41, 28, 35, 29, 36, 37, 51, 45, 32, 33, 47, 20], [3, 4, 18, 46, 53, 54, 48, 55, 42, 49, 43, 50, 44, 17, 24, 52, 25, 12, 6, 13, 7, 8, 9, 23, 10, 11, 5, 19, 26, 27, 14, 21, 15, 22, 16]], [[0, 14, 42, 15, 16, 44, 45, 52, 46, 33, 40, 41, 7, 35, 36, 9, 10, 24, 25, 53, 26, 20, 27, 21, 8, 2, 3, 17, 18, 19, 47, 54, 55, 49, 22, 50, 23, 51, 38, 11, 39, 12, 13], [1, 29, 43, 30, 37, 31, 4, 32, 5, 6, 34, 48, 28]], [[0, 28, 29, 30, 44, 51, 52, 53, 40, 54, 41, 55, 35, 8, 22, 23, 24, 18, 5, 12, 26, 13, 27, 7, 21, 49, 36, 50, 37, 10, 38, 32, 39, 33, 34], [1, 15, 2, 9, 3, 31, 45, 46, 47, 48, 42, 43, 16, 17, 4, 11, 25, 19, 6, 20, 14]]]

def label (x : Nat) : Pt := (⟨(x/7)%8,by omega⟩,⟨x%7,by omega⟩)
def number (p : Pt) := 7*p.1.val+p.2.val
def old (r x : Nat) := number (move (label r) (label x))
def owner (p : List Nat) (x : Nat) := p[x]?.getD 56
def orig := [1,7,14,28]
def atX (x : Nat) := rows.map fun p => owner p x
def before (x : Nat) := orig.map fun r => old r x
def count (p : List Nat) (r : Nat) :=
  ((List.range 56).filter fun x => owner p x == old r x).length
def matrix := rows.map fun p => orig.map fun r => count p r
def addSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a::l => if x≤a then x::a::l else a::addSorted x l
def ordered (l : List Nat) := l.foldr addSorted []
def follow (p l : List Nat) :=
  decide (3≤l.length) && ((l.map (owner p)) == (l.drop 1 ++ l.take 1))
def checkRow (p : List Nat) (ls : List (List Nat)) :=
  decide (p.length=56) && decide (ls.length%2=0) &&
  (ordered ls.flatten == List.range 56) && ls.all (follow p)

theorem replacement : (List.range 56).all (fun x =>
    ordered (atX x) == ordered (before x))=true := by decide +kernel

theorem partitions : rows.length=4 ∧ cycles.length=4 ∧
    (rows.zip cycles).all (fun z => checkRow z.1 z.2)=true := by decide +kernel

theorem counts : matrix=[[14,10,12,20],[14,26,10,6],[14,10,10,22],[14,10,24,8]] :=
  by decide +kernel

def tails (ls : List (List Nat)) :=
  56-(ls.map List.length).foldl max 0
theorem distances : (cycles.map tails).sum=87 ∧ 5*49+46*42+87=2264 :=
  by decide +kernel

end Trade908

#print axioms Trade908.replacement
#print axioms Trade908.partitions
#print axioms Trade908.counts
#print axioms Trade908.distances
