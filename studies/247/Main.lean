import Std
set_option autoImplicit false
namespace GridDistance
-- Each entry pairs the two lines at the same pair of axis endpoints.
abbrev Block := List Nat
abbrev Entry := Block × Block
def bit (test : Block → Bool) (b : Block) : Int := if test b then 1 else 0
def gap (t : Block → Bool) (e : Entry) : Int := bit t e.1 - bit t e.2
def edit (e : Entry) : Int := if e.1 = e.2 then 0 else 1
def total (l : List Entry) (f : Entry → Int) : Int := (l.map f).sum
def slice (l : List Entry) (t : Block → Bool) (col : Entry → Nat) (b : Nat) :=
  total l (fun e => if col e = b then gap t e else 0)
def cost (l : List Entry) := total l edit

theorem signed (l : List Entry) (t : Block → Bool) (weight : Entry → Int)
    (h : ∀ e, -1 ≤ weight e ∧ weight e ≤ 1) :
    total l (fun e => weight e * gap t e) ≤ cost l := by
  induction l with
  | nil => simp [total,cost]
  | cons e l ih =>
    have he : weight e * gap t e ≤ edit e := by
      have hw := h e
      by_cases q : e.1 = e.2
      · simp [edit,gap,q]
      · simp only [edit,if_neg q,gap,bit]
        split <;> split <;> simp <;> omega
    exact Int.add_le_add he ih

theorem threeColumns (l : List Entry) (t : Block → Bool) (col : Entry → Nat)
    (a b c : Nat) (bc : b ≠ c) :
    slice l t col a - slice l t col b - slice l t col c ≤ cost l := by
  induction l with
  | nil => simp [slice,total,cost]
  | cons e l ih =>
    have he : -edit e ≤ gap t e ∧ gap t e ≤ edit e := by
      by_cases q : e.1 = e.2
      · simp [edit,gap,q]
      · simp only [edit,if_neg q,gap,bit]
        split <;> split <;> decide
    simp only [slice,cost,total,List.map_cons,List.sum_cons] at ih ⊢
    split <;> split <;> split <;> omega

theorem lower (l : List Entry) (t : Block → Bool) (col : Entry → Nat)
    (h0 : slice l t col 0 = 2) (h12 : slice l t col 12 = -1)
    (h13 : slice l t col 13 = -1) : 4 ≤ cost l := by
  have h := threeColumns l t col 0 12 13 (by decide)
  omega

-- Replacing one entire cell cannot change two different coordinate positions.
def dist (a b : Block) : Int := if a = b then 0 else 1
theorem decode (l : List Entry) (r : Entry → Block) (d : 4 ≤ cost l)
    (one : total l (fun e => dist e.1 (r e)) ≤ 1) :
    3 ≤ total l (fun e => dist (r e) e.2) := by
  have tri : cost l ≤ total l (fun e => dist e.1 (r e)) +
      total l (fun e => dist (r e) e.2) := by
    clear d one
    induction l with
    | nil => simp [total,cost]
    | cons e l ih =>
      have he : edit e ≤ dist e.1 (r e) + dist (r e) e.2 := by
        unfold edit dist
        split <;> split <;> split <;> first | omega | simp_all
      simp only [cost,total,List.map_cons,List.sum_cons] at ih ⊢
      omega
  omega
#print axioms signed
#print axioms threeColumns
#print axioms lower
#print axioms decode
def data : List Entry := [
  ([0, 116, 156, 216, 223, 238, 245, 363], [0, 116, 156, 216, 223, 238, 245, 363]),
  ([2, 12, 146, 156, 169, 282, 297, 312], [2, 12, 146, 156, 169, 282, 297, 312]),
  ([13, 141, 156, 304, 333, 360, 374, 392], [13, 141, 156, 304, 333, 360, 374, 392]),
  ([31, 55, 84, 132, 156, 196, 276, 323], [31, 55, 84, 132, 156, 196, 276, 323]),
  ([11, 86, 88, 125, 156, 192, 318, 397], [11, 86, 88, 125, 156, 192, 318, 397]),
  ([26, 36, 156, 193, 281, 302, 379, 382], [26, 36, 156, 193, 281, 302, 379, 382]),
  ([20, 71, 122, 156, 166, 194, 203, 270], [20, 71, 122, 156, 166, 194, 203, 270]),
  ([136, 150, 156, 195, 221, 249, 316, 372], [136, 150, 156, 195, 221, 249, 316, 372]),
  ([0, 110, 126, 157, 208, 254, 305, 351], [0, 126, 139, 157, 208, 254, 305, 351]),
  ([12, 52, 93, 157, 199, 236, 265, 342], [12, 52, 93, 157, 199, 236, 265, 342]),
  ([13, 134, 157, 173, 198, 213, 234, 311], [13, 113, 157, 173, 198, 213, 234, 311]),
  ([15, 31, 78, 82, 157, 303, 327, 355], [15, 31, 78, 82, 157, 303, 327, 355]),
  ([18, 29, 157, 168, 192, 255, 298, 364], [18, 29, 157, 168, 192, 255, 298, 364]),
  ([3, 100, 157, 178, 193, 286, 322, 366], [3, 100, 157, 178, 193, 286, 322, 366]),
  ([138, 154, 157, 174, 194, 207, 287, 294], [138, 154, 157, 174, 194, 207, 287, 294]),
  ([16, 60, 94, 157, 195, 215, 348, 399], [16, 60, 94, 157, 195, 215, 348, 399]),
  ([0, 44, 91, 158, 190, 266, 269, 395], [0, 44, 91, 158, 190, 266, 269, 395]),
  ([1, 12, 130, 153, 158, 288, 292, 378], [1, 12, 130, 153, 158, 288, 292, 378]),
  ([13, 109, 147, 158, 259, 347, 368, 387], [13, 109, 147, 158, 259, 347, 368, 387]),
  ([31, 75, 133, 158, 176, 197, 319, 391], [31, 75, 133, 158, 176, 197, 319, 391]),
  ([33, 98, 121, 158, 192, 224, 278, 332], [33, 98, 121, 158, 192, 224, 278, 332]),
  ([63, 79, 137, 158, 193, 202, 350, 396], [63, 79, 137, 158, 193, 202, 350, 396]),
  ([17, 47, 64, 111, 143, 158, 194, 317], [17, 47, 64, 111, 143, 158, 194, 317]),
  ([48, 72, 73, 158, 195, 246, 340, 346], [48, 72, 73, 158, 195, 246, 340, 346]),
  ([0, 41, 101, 159, 218, 306, 373, 389], [0, 41, 101, 159, 218, 306, 373, 389]),
  ([5, 12, 159, 170, 185, 338, 375, 383], [5, 12, 159, 170, 185, 338, 375, 383]),
  ([13, 59, 159, 186, 314, 329, 356, 357], [13, 59, 159, 186, 314, 329, 356, 357]),
  ([31, 61, 159, 182, 220, 256, 261, 369], [31, 61, 159, 182, 220, 256, 261, 369]),
  ([114, 151, 159, 192, 217, 239, 263, 274], [114, 151, 159, 192, 217, 239, 263, 274]),
  ([4, 39, 95, 144, 159, 193, 258, 320], [4, 39, 95, 144, 159, 193, 258, 320]),
  ([30, 62, 65, 68, 159, 194, 386, 393], [30, 62, 65, 68, 159, 194, 386, 393]),
  ([67, 108, 128, 159, 195, 222, 310, 353], [67, 108, 128, 159, 195, 222, 310, 353]),
  ([0, 21, 51, 104, 160, 179, 272, 293], [0, 21, 51, 104, 160, 179, 272, 293]),
  ([12, 92, 131, 160, 237, 330, 354, 376], [12, 92, 131, 160, 237, 330, 354, 376]),
  ([7, 13, 149, 160, 188, 191, 339, 384], [7, 13, 149, 160, 188, 191, 339, 384]),
  ([8, 28, 31, 54, 103, 106, 160, 164], [8, 28, 31, 54, 103, 106, 160, 164]),
  ([10, 99, 107, 160, 175, 181, 192, 206], [10, 99, 107, 160, 175, 181, 192, 206]),
  ([53, 56, 70, 160, 193, 205, 240, 289], [53, 56, 70, 160, 193, 205, 240, 289]),
  ([23, 40, 160, 194, 277, 279, 358, 371], [23, 40, 160, 194, 277, 279, 358, 371]),
  ([38, 42, 81, 160, 195, 242, 244, 291], [38, 42, 81, 160, 195, 242, 244, 291]),
  ([0, 113, 161, 204, 268, 275, 308, 390], [0, 134, 161, 204, 268, 275, 308, 390]),
  ([12, 139, 161, 235, 280, 307, 352, 394], [12, 110, 161, 235, 280, 307, 352, 394]),
  ([13, 32, 90, 161, 165, 231, 252, 380], [13, 32, 90, 161, 165, 231, 252, 380]),
  ([19, 31, 161, 167, 219, 295, 296, 362], [19, 31, 161, 167, 219, 295, 296, 362]),
  ([97, 135, 161, 177, 192, 210, 226, 229], [97, 135, 161, 177, 192, 210, 226, 229]),
  ([115, 142, 161, 180, 193, 271, 325, 335], [115, 142, 161, 180, 193, 271, 325, 335]),
  ([9, 127, 152, 161, 194, 214, 341, 361], [9, 127, 152, 161, 194, 214, 341, 361]),
  ([24, 27, 140, 161, 195, 233, 331, 381], [24, 27, 140, 161, 195, 233, 331, 381]),
  ([0, 35, 124, 162, 209, 324, 334, 359], [0, 35, 124, 162, 209, 324, 334, 359]),
  ([12, 43, 49, 74, 119, 162, 183, 349], [12, 43, 49, 74, 119, 162, 183, 349]),
  ([13, 89, 162, 230, 253, 264, 300, 343], [13, 89, 162, 230, 253, 264, 300, 343]),
  ([31, 46, 85, 117, 162, 336, 388, 398], [31, 46, 85, 117, 162, 336, 388, 398]),
  ([37, 77, 145, 162, 184, 192, 228, 290], [37, 77, 145, 162, 184, 192, 228, 290]),
  ([120, 148, 162, 193, 247, 283, 285, 299], [120, 148, 162, 193, 247, 283, 285, 299]),
  ([50, 58, 162, 194, 225, 257, 328, 377], [50, 58, 162, 194, 225, 257, 328, 377]),
  ([76, 83, 162, 195, 262, 301, 313, 321], [76, 83, 162, 195, 262, 301, 313, 321]),
  ([0, 102, 163, 172, 241, 315, 365, 370], [0, 102, 163, 172, 241, 315, 365, 370]),
  ([12, 14, 87, 96, 112, 163, 250, 309], [12, 14, 87, 96, 112, 163, 250, 309]),
  ([13, 22, 80, 123, 163, 171, 227, 260], [13, 22, 80, 123, 163, 171, 227, 260]),
  ([25, 31, 163, 189, 243, 273, 345, 385], [25, 31, 163, 189, 243, 273, 345, 385]),
  ([45, 57, 163, 192, 200, 211, 248, 251], [45, 57, 163, 192, 200, 211, 248, 251]),
  ([34, 105, 155, 163, 187, 193, 201, 326], [34, 105, 155, 163, 187, 193, 201, 326]),
  ([6, 66, 69, 118, 163, 194, 232, 267], [6, 66, 69, 118, 163, 194, 232, 267]),
  ([129, 163, 195, 212, 284, 337, 344, 367], [129, 163, 195, 212, 284, 337, 344, 367])]
def test (b : Block) := b.any (fun x => 108 ≤ x && x ≤ 115)
def column (e : Entry) := (e.1.find? (fun x => [0,12,13,31,192,193,194,195].contains x)).getD 400
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
theorem checkData : data.length = 64 ∧
    slice data test column 0 = 2 ∧ slice data test column 12 = -1 ∧
    slice data test column 13 = -1 ∧ cost data = 4 := by decide
#print axioms checkData
end GridDistance

namespace Replacement
-- a,b,c,d correspond to points 110,139,113,134 respectively.
structure Trace where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  ab : ¬(a ∧ b)
  ac : ¬(a ∧ c)
  bd : ¬(b ∧ d)
  cd : ¬(c ∧ d)

def mark (b : Bool) : Nat := if b then 1 else 0
def cnt (s : List Trace) (p : Trace → Bool) := (s.map (fun l => mark (p l))).sum
def ad (e : Trace) := e.a && e.d
def bc (e : Trace) := e.b && e.c

theorem each (e : Trace) :
    mark e.a + mark e.b + mark e.c + mark e.d ≤
    1 + mark (ad e) + mark (bc e) := by
  rcases e with ⟨a,b,c,d,h1,h2,h3,h4⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [mark,ad,bc] at * <;> first | exact h1 ⟨rfl,rfl⟩ | exact h2 ⟨rfl,rfl⟩ | exact h3 ⟨rfl,rfl⟩ | exact h4 ⟨rfl,rfl⟩

theorem count (s : List Trace) :
    cnt s Trace.a + cnt s Trace.b + cnt s Trace.c + cnt s Trace.d ≤
    s.length + cnt s ad + cnt s bc := by
  induction s with
  | nil => simp [cnt]
  | cons x s ih =>
    have h := each x
    simp only [cnt,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem outside (s : List Trace)
    (a : 7 ≤ cnt s Trace.a) (b : 7 ≤ cnt s Trace.b)
    (c : 7 ≤ cnt s Trace.c) (d : 7 ≤ cnt s Trace.d)
    (x : cnt s ad ≤ 1) (y : cnt s bc ≤ 1) :
    26 ≤ s.length := by
  have h := count s
  omega

-- Seven retained mates must be separated in the opposite completion.
theorem separate {α β : Type} (M : List α) (f : α → β)
    (unique : ∀ x ∈ M, ∀ y ∈ M, f x = f y → x = y)
    (distinct : M.Nodup) : (M.map f).Nodup := by
  induction M with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at distinct
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
      have e := unique x (by simp [hx]) a (by simp) eq
      exact distinct.1 (e ▸ hx)
    · exact ih (fun x hx y hy => unique x (by simp [hx]) y (by simp [hy])) distinct.2

#print axioms each
#print axioms count
#print axioms outside
#print axioms separate
end Replacement
