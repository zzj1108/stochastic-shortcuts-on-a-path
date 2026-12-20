import Std
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace Prices
variable {α β : Type}
def S (l : List α) (f : α → Int) := (l.map f).sum
theorem plus (l : List α) (a b : α → Int) :
    S l (fun x => a x + b x) = S l a + S l b := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [S,List.map_cons,List.sum_cons] at *; omega
theorem scale (l : List α) (c : Int) (f : α → Int) :
    S l (fun x => c * f x) = c * S l f := by
  induction l with
  | nil => simp [S]
  | cons x l ih => simp only [S,List.map_cons,List.sum_cons,Int.mul_add] at *;rw [ih]
theorem swap (l : List α) (r : List β) (f : α → β → Int) :
    S l (fun x => S r (f x)) = S r (fun y => S l (fun x => f x y)) := by
  induction l with
  | nil =>
    induction r with
    | nil => rfl
    | cons y r h => simpa [S] using h
  | cons x l ih =>
    change S r (f x) + S l (fun z => S r (f z)) =
      S r (fun y => f x y + S l (fun z => f z y))
    rw [plus,ih]
theorem leSum (l : List α) (a b : α → Int) (h : ∀ x ∈ l, a x ≤ b x) :
    S l a ≤ S l b := by
  induction l with
  | nil => simp [S]
  | cons x l ih =>
    exact Int.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem charge (lines : List α) (items : List β) (use : α → β → Int)
    (fee cap : β → Int) (savings : α → Int) (den : Int)
    (legal : ∀ y ∈ items, S lines (fun x => use x y) ≤ cap y)
    (tight : ∀ y ∈ items, fee y < 0 → S lines (fun x => use x y) = cap y)
    (priced : ∀ x ∈ lines, den * savings x ≤ S items (fun y => fee y * use x y)) :
    den * S lines savings ≤ S items (fun y => fee y * cap y) := by
  have h := leSum lines _ _ priced
  rw [scale,swap lines items (fun x y => fee y * use x y)] at h
  apply Int.le_trans h
  apply leSum
  intro y hy
  rw [scale]
  by_cases e : fee y < 0
  · rw [tight y hy e]; exact Int.le_refl _
  · exact Int.mul_le_mul_of_nonneg_left (legal y hy) (by omega)

theorem packing (l : List α) (k : α → Int) (s : α → Int)
    (h : ∀ x ∈ l, k x ≤ 1+s x) :
    S l k ≤ l.length + S l s := by
  induction l with
  | nil => simp [S]
  | cons x l ih =>
    have a := h x (by simp)
    have b := ih (fun z hz => h z (by simp [hz]))
    simp only [S,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add] at b ⊢
    omega

theorem contradictionAt194 (l : List α) (k s : α → Int) (den budget : Int)
    (n : l.length=43) (a : S l k=58) (b : ∀ x ∈ l, k x ≤ 1+s x)
    (c : den*S l s ≤ budget) (d : 0 < den) (e : budget < den*15) : False := by
  have p := packing l k s b
  have q : 15 ≤ S l s := by omega
  have v := Int.mul_le_mul_of_nonneg_left q (Int.le_of_lt d)
  omega
#print axioms charge
#print axioms contradictionAt194
def firstBudget : List Int := [-300, -300, 128, 2, 3, 198, -22, -300, 16, 18, 2, 3, 22, 19, 19, 3, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 3, 1, 1, 1, 1, -82, -115, 3, 2, 39, 3, 1, 1, 2, 1, 2, 5, 3, 2, 109, 6, 1, 2, 34, 3, 75, 1, 1, 1, 1, 1, 1, 2, 74, 2, 2, 20, 20, 1, 43, 71, 3, 1, 1, 2, 1, 4, 1, 3, 2, 17, 1, 54, 82]
def firstTypes : List (Int × Int) := [(2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 19), (2, 20), (2, 22), (2, 23), (2, 24), (2, 25), (2, 26), (2, 27), (2, 31), (2, 34), (2, 36), (2, 37), (2, 38), (2, 39), (2, 40), (2, 41), (2, 42), (2, 43), (2, 44), (2, 45), (2, 46), (2, 47), (2, 48), (2, 49), (2, 50), (2, 51), (2, 52), (2, 53), (2, 57), (2, 58), (2, 59), (2, 60), (2, 61), (2, 62), (2, 63), (2, 64), (2, 65), (2, 66), (2, 67), (2, 69), (2, 74), (2, 75), (2, 76), (2, 77), (2, 78), (2, 79), (2, 80), (2, 81), (2, 82), (2, 83), (2, 84), (2, 86), (2, 87), (2, 88), (2, 90), (2, 91), (2, 92), (2, 93), (2, 97), (2, 99), (2, 102), (2, 103), (2, 104), (2, 106), (2, 112), (2, 113), (2, 114), (2, 115), (2, 116), (2, 117), (2, 119), (2, 120), (2, 122), (2, 123), (2, 129), (2, 130), (2, 132), (2, 133), (2, 139), (2, 140), (2, 144), (2, 146), (2, 147), (2, 148), (2, 171), (2, 172), (2, 177), (2, 179), (2, 182), (2, 187), (2, 192), (2, 201), (2, 202), (2, 203), (2, 204), (2, 212), (2, 242), (2, 246), (2, 250), (2, 331), (3, 6), (3, 7), (3, 8), (3, 9), (3, 12), (3, 44), (3, 45), (3, 48), (3, 49)]
theorem firstCheck : firstBudget.sum = 44 ∧ firstBudget.sum < 3 * 15 ∧
    (firstTypes.all (fun x => decide (3 * (x.1 - 1) ≤ x.2))) = true := by decide
#print axioms firstCheck
def secondBudget : List Int := [-300, -300, 1, 2, 2, 1, 1, -2, -300, 1, 1, 3, 290, 3, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, -20, -35, 3, 2, 19, 4, 1, 2, 1, 1, 2, 3, 5, 3, 2, 31, 3, 3, 13, 2, 36, 1, 1, 2, 251, 1, 207, 1, 15, 1, 3, 3, 1, 1, 2, 12, 2, 3, 1, 2, 2, 2, 1, 1, 2, 2, 18, 1, 1]
def secondTypes : List (Int × Int) := [(2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 15), (2, 16), (2, 17), (2, 18), (2, 19), (2, 20), (2, 21), (2, 22), (2, 23), (2, 24), (2, 25), (2, 26), (2, 27), (2, 28), (2, 29), (2, 30), (2, 31), (2, 32), (2, 33), (2, 34), (2, 35), (2, 36), (2, 37), (2, 38), (2, 39), (2, 40), (2, 42), (2, 43), (2, 44), (2, 45), (2, 46), (2, 47), (2, 49), (2, 53), (2, 54), (2, 55), (2, 69), (2, 77), (2, 206), (2, 209), (2, 210), (2, 211), (2, 212), (2, 213), (2, 214), (2, 215), (2, 216), (2, 229), (2, 230), (2, 231), (2, 232), (2, 233), (2, 235), (2, 236), (2, 242), (2, 243), (2, 257), (2, 258), (2, 260), (2, 262), (2, 276), (2, 287), (2, 289), (2, 292), (2, 293), (2, 294), (2, 295), (2, 297), (2, 298), (2, 316), (2, 319), (2, 502), (2, 503), (2, 504), (2, 505), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (3, 33)]
theorem secondCheck : secondBudget.sum = 44 ∧ secondBudget.sum < 3 * 15 ∧
    (secondTypes.all (fun x => decide (3 * (x.1 - 1) ≤ x.2))) = true := by decide
#print axioms secondCheck
end Prices
