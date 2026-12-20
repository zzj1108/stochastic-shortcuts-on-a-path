import Std
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace Necessary
-- Each row is a mask on the vertices strictly after its own vertex.
-- The mask m is indexed from the current first vertex.
inductive Has : List Nat → Nat → Nat → Prop where
  | empty {g m} : Has g m 0
  | skip {a g m k} : Has g (m / 2) k → Has (a :: g) m k
  | take {a g m k} : m % 2 = 1 → Has g ((m / 2) &&& a) k → Has (a :: g) m (k+1)

def absent : List Nat → Nat → Nat → Bool
  | [], _, k => k != 0
  | _ :: _, _, 0 => false
  | a :: g, m, k+1 =>
    if m == 0 then true else
      absent g (m/2) (k+1) && (m%2 != 1 || absent g ((m/2) &&& a) k)

theorem zero {g : List Nat} {k : Nat} (p : Has g 0 k) : k=0 := by
  induction g with
  | nil => cases p; rfl
  | cons a g ih =>
    cases p with
    | empty => rfl
    | skip h => exact ih h
    | take e _ => contradiction

theorem sound {g : List Nat} {m k : Nat} (h : absent g m k = true) : ¬Has g m k := by
  intro p
  induction p with
  | @empty g m => cases g <;> simp [absent] at h
  | @skip a g m k p ih =>
    cases k with
    | zero => simp [absent] at h
    | succ k =>
      by_cases e : m = 0
      · subst m; have q : k+1=0 := zero p; omega
      · apply ih
        simp [absent,e] at h
        exact h.1
  | @take a g m k e p ih =>
    have z : m ≠ 0 := by omega
    apply ih
    simp [absent,z,e] at h
    exact h.2

def ok (g : List Nat) : Bool := absent g (2^g.length-1) 5
theorem noFive (g : List Nat) (h : ok g = true) : ¬Has g (2^g.length-1) 5 := sound h
#print axioms noFive
-- first / 108, 165
def g0 : List Nat := [8504376, 202, 714220, 256, 4800, 844, 499968, 139266, 64, 4, 8272, 12560, 1812, 2058, 38, 251, 259, 64, 32, 34, 17, 6, 1, 1, 0, 0]
theorem no0 : ¬Has g0 (2^g0.length-1) 5 := noFive _ (by decide)
#print axioms no0
-- first / 108, 166
def g1 : List Nat := [4206705, 263744, 16950, 19854, 198704, 214608, 99144, 48416, 14337, 32, 80, 530, 137, 313, 288, 175, 40, 36, 5, 2, 0, 1, 0, 0]
theorem no1 : ¬Has g1 (2^g1.length-1) 5 := noFive _ (by decide)
#print axioms no1
-- first / 108, 169
def g2 : List Nat := [204, 4653456, 9427175, 1224728, 2140556, 1035936, 403456, 36864, 18432, 42090, 13480, 5122, 12674, 465, 540, 860, 148, 4, 32, 8, 49, 28, 4, 4, 0, 0, 0]
theorem no2 : ¬Has g2 (2^g2.length-1) 5 := noFive _ (by decide)
#print axioms no2
-- first / 108, 170
def g3 : List Nat := [68615, 360516, 548036, 795882, 241923, 32788, 35840, 520, 4372, 914, 5186, 1267, 133, 908, 338, 66, 75, 41, 20, 2, 0, 1, 0, 0]
theorem no3 : ¬Has g3 (2^g3.length-1) 5 := noFive _ (by decide)
#print axioms no3
-- first / 108, 171
def g4 : List Nat := [371846, 87106, 23200, 45729, 664, 3912, 1552, 786, 288, 38, 35, 31, 120, 31, 16, 13, 2, 1, 0, 0]
theorem no4 : ¬Has g4 (2^g4.length-1) 5 := noFive _ (by decide)
#print axioms no4
-- first / 109, 166
def g5 : List Nat := [17301508, 5318041, 1452816, 3294336, 1491968, 557160, 212996, 16384, 258, 16, 6144, 1026, 256, 2068, 1332, 194, 0, 136, 2, 13, 6, 0, 0, 1, 0, 0]
theorem no5 : ¬Has g5 (2^g5.length-1) 5 := noFive _ (by decide)
#print axioms no5
-- first / 109, 168
def g6 : List Nat := [17580124, 838862098, 308354150, 239233587, 20190720, 35919648, 18221312, 7082112, 395584, 2490400, 262152, 275458, 136, 41024, 23571, 32780, 6596, 132, 3201, 178, 1347, 10, 32, 128, 2, 13, 3, 3, 0, 0, 0, 0]
theorem no6 : ¬Has g6 (2^g6.length-1) 5 := noFive _ (by decide)
#print axioms no6
-- first / 109, 169
def g7 : List Nat := [17039382, 8912908, 6719859, 13275777, 2965856, 2099616, 1034768, 9000, 393220, 90304, 78867, 32940, 19492, 9730, 3649, 24, 684, 222, 164, 128, 4, 48, 10, 2, 0, 0, 0, 0]
theorem no7 : ¬Has g7 (2^g7.length-1) 5 := noFive _ (by decide)
#print axioms no7
-- first / 109, 170
def g8 : List Nat := [822460458, 7155626090, 570425776, 1090687007, 88118288, 135812624, 72117568, 69476992, 22413384, 23068672, 9965576, 1057296, 16672, 1114128, 591936, 139820, 1196, 2, 14401, 4192, 1156, 2496, 2305, 40, 257, 256, 3, 8, 36, 0, 8, 6, 0, 1, 0]
theorem no8 : ¬Has g8 (2^g8.length-1) 5 := noFive _ (by decide)
#print axioms no8
-- first / 109, 171
def g9 : List Nat := [1346572, 2097288, 270697, 361384, 368962, 55296, 1180, 16484, 2304, 544, 3969, 1170, 896, 264, 424, 200, 0, 4, 4, 4, 0, 0, 0, 0]
theorem no9 : ¬Has g9 (2^g9.length-1) 5 := noFive _ (by decide)
#print axioms no9
-- first / 111, 166
def g10 : List Nat := [6785, 6688, 560, 1914, 0, 2, 0, 8, 4, 24, 1, 1, 0, 0, 0]
theorem no10 : ¬Has g10 (2^g10.length-1) 5 := noFive _ (by decide)
#print axioms no10
-- first / 111, 168
def g11 : List Nat := [229504, 88896, 51748, 29740, 0, 15, 427, 196, 274, 10, 129, 16, 0, 2, 1, 0, 0, 0, 0]
theorem no11 : ¬Has g11 (2^g11.length-1) 5 := noFive _ (by decide)
#print axioms no11
-- first / 111, 170
def g12 : List Nat := [360451, 346626, 69648, 4, 65536, 32939, 17449, 2132, 1666, 0, 516, 18, 9, 64, 104, 33, 1, 0, 1, 2, 1, 0]
theorem no12 : ¬Has g12 (2^g12.length-1) 5 := noFive _ (by decide)
#print axioms no12
-- first / 112, 165
def g13 : List Nat := [2068, 837634, 1026, 202200, 8993, 65088, 32, 8461, 2052, 836, 1058, 0, 96, 68, 1, 32, 4, 1, 1, 1, 0, 0]
theorem no13 : ¬Has g13 (2^g13.length-1) 5 := noFive _ (by decide)
#print axioms no13
-- first / 112, 168
def g14 : List Nat := [262348, 20978212, 791645, 6918400, 3193619, 1030, 1678080, 849216, 246338, 147544, 45664, 16456, 292, 1376, 4224, 384, 38, 0, 50, 36, 6, 16, 16, 0, 0, 2, 0, 0]
theorem no14 : ¬Has g14 (2^g14.length-1) 5 := noFive _ (by decide)
#print axioms no14
-- first / 112, 169
def g15 : List Nat := [206046802, 62784512, 55851042, 3645582, 4516096, 2266160, 4162372, 132380, 8960, 228369, 2048, 33792, 516, 1026, 136, 1356, 16, 636, 523, 288, 84, 0, 32, 0, 0, 0, 1, 0, 0]
theorem no15 : ¬Has g15 (2^g15.length-1) 5 := noFive _ (by decide)
#print axioms no15
-- first / 112, 170
def g16 : List Nat := [20980742, 9175047, 2045968, 1089568, 1905424, 544, 297488, 131080, 16672, 2390, 8, 324, 2088, 405, 4, 32, 16, 5, 80, 50, 14, 5, 0, 0, 0, 0]
theorem no16 : ¬Has g16 (2^g16.length-1) 5 := noFive _ (by decide)
#print axioms no16
-- first / 112, 171
def g17 : List Nat := [8560653, 15209408, 2928643, 3919106, 98624, 225284, 4480, 81, 904, 260, 136, 9232, 2754, 281, 10, 44, 272, 32, 66, 36, 0, 1, 1, 0, 0, 0]
theorem no17 : ¬Has g17 (2^g17.length-1) 5 := noFive _ (by decide)
#print axioms no17
-- first / 113, 165
def g18 : List Nat := [12665014, 4784157, 128, 180224, 1120, 612, 175632, 51712, 32778, 8324, 2312, 4168, 2531, 288, 193, 35, 4, 26, 9, 2, 1, 2, 0, 0, 0]
theorem no18 : ¬Has g18 (2^g18.length-1) 5 := noFive _ (by decide)
#print axioms no18
-- first / 113, 169
def g19 : List Nat := [202375246, 338108422, 68222976, 67212808, 11935756, 152592, 5797888, 20488, 2144, 658773, 32858, 16417, 10258, 115282, 9144, 3250, 3288, 6177, 1155, 96, 772, 16, 112, 100, 16, 16, 0, 0, 0, 0, 0]
theorem no19 : ¬Has g19 (2^g19.length-1) 5 := noFive _ (by decide)
#print axioms no19
-- first / 113, 171
def g20 : List Nat := [25718918, 1061376, 4522016, 1232456, 91440, 23600, 14368, 4624, 76179, 461, 2146, 2756, 142, 624, 739, 546, 440, 2, 16, 17, 8, 13, 1, 0, 0, 0]
theorem no20 : ¬Has g20 (2^g20.length-1) 5 := noFive _ (by decide)
#print axioms no20
-- first / 114, 166
def g21 : List Nat := [6979657, 30, 3542030, 133824, 868872, 333600, 112736, 106644, 8710, 2, 1098, 532, 2059, 96, 537, 394, 7, 0, 5, 4, 9, 5, 0, 0, 0]
theorem no21 : ¬Has g21 (2^g21.length-1) 5 := noFive _ (by decide)
#print axioms no21
-- first / 114, 168
def g22 : List Nat := [671858, 104859285, 130077221, 525, 18875553, 28493696, 12110112, 1771984, 2261088, 131912, 133152, 16384, 5823, 1107, 33483, 17410, 128, 3073, 280, 817, 48, 128, 16, 36, 0, 24, 8, 0, 0, 1, 0]
theorem no22 : ¬Has g22 (2^g22.length-1) 5 := noFive _ (by decide)
#print axioms no22
-- first / 114, 169
def g23 : List Nat := [159908181, 114583622, 17662237, 21529089, 5043136, 810120, 2599136, 156206, 280, 139296, 131072, 84371, 40971, 4162, 0, 2563, 136, 1282, 64, 260, 0, 12, 17, 26, 0, 4, 0, 0, 0]
theorem no23 : ¬Has g23 (2^g23.length-1) 5 := noFive _ (by decide)
#print axioms no23
-- first / 114, 170
def g24 : List Nat := [92555351, 2101814, 77607428, 42860800, 53084352, 17351432, 9437192, 2048, 2250812, 20490, 524292, 394453, 67777, 24609, 33824, 7616, 6168, 832, 517, 1025, 8, 57, 0, 113, 17, 0, 3, 4, 3, 0, 0]
theorem no24 : ¬Has g24 (2^g24.length-1) 5 := noFive _ (by decide)
#print axioms no24
-- first / 115, 165
def g25 : List Nat := [1609996, 1064969, 7, 262276, 154072, 63592, 192, 0, 4376, 0, 2, 594, 392, 395, 128, 1, 3, 8, 0, 1, 0, 0, 0]
theorem no25 : ¬Has g25 (2^g25.length-1) 5 := noFive _ (by decide)
#print axioms no25
-- first / 115, 166
def g26 : List Nat := [4160, 263, 4232, 1856, 176, 192, 192, 8, 15, 2, 21, 0, 1, 0, 0, 0]
theorem no26 : ¬Has g26 (2^g26.length-1) 5 := noFive _ (by decide)
#print axioms no26
-- first / 115, 168
def g27 : List Nat := [2063, 2129984, 1371152, 434560, 475680, 18576, 8512, 16392, 512, 2048, 2175, 469, 168, 773, 2, 86, 105, 24, 4, 0, 2, 0, 0, 0]
theorem no27 : ¬Has g27 (2^g27.length-1) 5 := noFive _ (by decide)
#print axioms no27
-- first / 115, 169
def g28 : List Nat := [20447232, 3129402, 22020149, 12652545, 2801856, 860680, 1074372, 164870, 12432, 2048, 1048, 32845, 34, 7314, 5480, 100, 760, 216, 366, 34, 8, 16, 0, 6, 0, 0, 0, 0]
theorem no28 : ¬Has g28 (2^g28.length-1) 5 := noFive _ (by decide)
#print axioms no28
-- first / 115, 170
def g29 : List Nat := [17303666, 50593827, 4980736, 8521742, 1327109, 1048848, 156090, 229636, 418005, 149340, 19982, 25362, 5480, 8580, 2440, 608, 432, 136, 4, 9, 66, 20, 0, 7, 0, 2, 1, 0]
theorem no29 : ¬Has g29 (2^g29.length-1) 5 := noFive _ (by decide)
#print axioms no29
-- second / 108, 165
def g30 : List Nat := [8504376, 202, 714220, 256, 4800, 844, 499968, 139266, 64, 4, 8272, 12560, 1812, 2058, 38, 251, 259, 64, 32, 34, 17, 6, 1, 1, 0, 0]
theorem no30 : ¬Has g30 (2^g30.length-1) 5 := noFive _ (by decide)
#print axioms no30
-- second / 108, 166
def g31 : List Nat := [4206705, 263744, 16950, 19854, 198704, 214608, 99144, 48416, 14337, 32, 80, 530, 137, 313, 288, 175, 40, 36, 5, 2, 0, 1, 0, 0]
theorem no31 : ¬Has g31 (2^g31.length-1) 5 := noFive _ (by decide)
#print axioms no31
-- second / 108, 169
def g32 : List Nat := [204, 4653456, 9427175, 1224728, 2140556, 1035936, 403456, 36864, 18432, 42346, 13480, 5122, 12674, 465, 540, 604, 148, 4, 32, 8, 16, 28, 4, 4, 0, 0, 0]
theorem no32 : ¬Has g32 (2^g32.length-1) 5 := noFive _ (by decide)
#print axioms no32
-- second / 108, 170
def g33 : List Nat := [68615, 360516, 548036, 795882, 241923, 32788, 35840, 520, 4372, 914, 5186, 1267, 133, 908, 338, 66, 75, 9, 20, 2, 0, 1, 0, 0]
theorem no33 : ¬Has g33 (2^g33.length-1) 5 := noFive _ (by decide)
#print axioms no33
-- second / 108, 171
def g34 : List Nat := [371846, 87106, 23200, 45729, 664, 3912, 1552, 850, 288, 38, 35, 31, 112, 31, 16, 13, 0, 1, 0, 0]
theorem no34 : ¬Has g34 (2^g34.length-1) 5 := noFive _ (by decide)
#print axioms no34
-- second / 109, 166
def g35 : List Nat := [5318041, 1452816, 3294336, 1491968, 557160, 212996, 16644, 258, 16, 6144, 5122, 256, 2068, 1332, 194, 0, 136, 2, 13, 6, 0, 0, 1, 0, 0]
theorem no35 : ¬Has g35 (2^g35.length-1) 5 := noFive _ (by decide)
#print axioms no35
-- second / 109, 168
def g36 : List Nat := [8790062, 419431049, 239233587, 20190720, 35919648, 18221312, 7082112, 395584, 2490400, 266268, 275458, 136, 41024, 23571, 32780, 6596, 132, 3201, 178, 1347, 10, 32, 128, 2, 13, 3, 3, 0, 0, 0, 0]
theorem no36 : ¬Has g36 (2^g36.length-1) 5 := noFive _ (by decide)
#print axioms no36
-- second / 109, 169
def g37 : List Nat := [8519691, 6719859, 13275777, 2965856, 2099616, 1034768, 9000, 393220, 90304, 78867, 32940, 19492, 9730, 3649, 24, 684, 222, 164, 128, 4, 48, 10, 2, 0, 0, 0, 0]
theorem no37 : ¬Has g37 (2^g37.length-1) 5 := noFive _ (by decide)
#print axioms no37
-- second / 109, 170
def g38 : List Nat := [411230229, 570425840, 1090687007, 88118288, 135814672, 72117568, 69476992, 22413384, 23068720, 9965576, 1057296, 16672, 1114128, 591936, 139820, 1196, 32770, 14401, 4192, 1156, 2496, 2305, 40, 257, 256, 3, 8, 36, 0, 0, 6, 0, 1, 0]
theorem no38 : ¬Has g38 (2^g38.length-1) 5 := noFive _ (by decide)
#print axioms no38
-- second / 109, 171
def g39 : List Nat := [673286, 270697, 361384, 368962, 55296, 1180, 16484, 2304, 544, 3969, 1170, 896, 264, 424, 200, 0, 4, 4, 4, 0, 0, 0, 0]
theorem no39 : ¬Has g39 (2^g39.length-1) 5 := noFive _ (by decide)
#print axioms no39
-- second / 111, 166
def g40 : List Nat := [6785, 6688, 560, 1914, 0, 2, 0, 8, 4, 24, 1, 1, 0, 0, 0]
theorem no40 : ¬Has g40 (2^g40.length-1) 5 := noFive _ (by decide)
#print axioms no40
-- second / 111, 168
def g41 : List Nat := [229504, 88896, 51748, 29740, 0, 15, 427, 196, 274, 10, 129, 16, 0, 2, 1, 0, 0, 0, 0]
theorem no41 : ¬Has g41 (2^g41.length-1) 5 := noFive _ (by decide)
#print axioms no41
-- second / 111, 170
def g42 : List Nat := [360451, 346626, 69648, 4, 65536, 32939, 17449, 2132, 1666, 0, 516, 18, 9, 64, 104, 33, 1, 0, 1, 0, 1, 0]
theorem no42 : ¬Has g42 (2^g42.length-1) 5 := noFive _ (by decide)
#print axioms no42
-- second / 112, 165
def g43 : List Nat := [1034, 418817, 202200, 8993, 65088, 32, 8461, 2052, 836, 1058, 0, 96, 68, 1, 32, 4, 1, 1, 1, 0, 0]
theorem no43 : ¬Has g43 (2^g43.length-1) 5 := noFive _ (by decide)
#print axioms no43
-- second / 112, 168
def g44 : List Nat := [131174, 10489106, 6918400, 3193619, 1030, 1678080, 849216, 246338, 147544, 45664, 16460, 292, 1376, 4240, 384, 38, 0, 50, 52, 6, 16, 16, 0, 0, 2, 0, 0]
theorem no44 : ¬Has g44 (2^g44.length-1) 5 := noFive _ (by decide)
#print axioms no44
-- second / 112, 169
def g45 : List Nat := [206046802, 62784512, 55851042, 3645582, 4516096, 2266160, 4162372, 132380, 8960, 228369, 2048, 33792, 516, 1026, 136, 1356, 16, 636, 515, 288, 84, 0, 32, 0, 0, 0, 1, 0, 0]
theorem no45 : ¬Has g45 (2^g45.length-1) 5 := noFive _ (by decide)
#print axioms no45
-- second / 112, 170
def g46 : List Nat := [10490371, 2045968, 1089568, 1905424, 544, 297488, 131080, 16672, 2390, 8, 324, 2088, 405, 4, 32, 16, 5, 80, 50, 14, 5, 0, 0, 0, 0]
theorem no46 : ¬Has g46 (2^g46.length-1) 5 := noFive _ (by decide)
#print axioms no46
-- second / 112, 171
def g47 : List Nat := [8560653, 15209408, 2928643, 3919106, 98624, 225284, 4480, 83, 904, 324, 136, 9232, 2242, 281, 10, 45, 280, 32, 66, 36, 0, 1, 1, 0, 0, 0]
theorem no47 : ¬Has g47 (2^g47.length-1) 5 := noFive _ (by decide)
#print axioms no47
-- second / 113, 168
def g48 : List Nat := [402657042, 278529, 201336785, 203065856, 19021076, 58796264, 16908544, 1069120, 136, 78576, 16400, 65552, 262144, 173122, 65561, 43632, 17712, 5184, 3715, 192, 624, 416, 2, 66, 37, 16, 24, 8, 0, 0, 1, 0]
theorem no48 : ¬Has g48 (2^g48.length-1) 5 := noFive _ (by decide)
#print axioms no48
-- second / 113, 169
def g49 : List Nat := [17039466, 37589669, 8667137, 12759104, 4207494, 38160, 10256, 1024, 528, 66521, 8212, 4104, 28968, 2524, 1240, 3105, 641, 96, 128, 16, 48, 52, 8, 8, 0, 0, 0, 0]
theorem no49 : ¬Has g49 (2^g49.length-1) 5 := noFive _ (by decide)
#print axioms no49
-- second / 113, 171
def g50 : List Nat := [1087490, 1970691, 265472, 353816, 45600, 11808, 7200, 2048, 1160, 10849, 114, 354, 71, 483, 290, 248, 2, 0, 9, 0, 7, 0, 0, 0]
theorem no50 : ¬Has g50 (2^g50.length-1) 5 := noFive _ (by decide)
#print axioms no50
-- second / 114, 166
def g51 : List Nat := [6979657, 30, 3542030, 133824, 868872, 333600, 112736, 106644, 8710, 2, 1098, 532, 2059, 104, 537, 394, 7, 0, 5, 4, 9, 5, 0, 0, 0]
theorem no51 : ¬Has g51 (2^g51.length-1) 5 := noFive _ (by decide)
#print axioms no51
-- second / 114, 168
def g52 : List Nat := [671858, 104859285, 130077221, 525, 18875569, 28493696, 12110112, 1771984, 2261088, 133992, 133152, 16384, 5823, 1107, 33483, 17538, 128, 3073, 280, 817, 56, 128, 16, 36, 0, 24, 8, 0, 0, 1, 0]
theorem no52 : ¬Has g52 (2^g52.length-1) 5 := noFive _ (by decide)
#print axioms no52
-- second / 114, 169
def g53 : List Nat := [159908181, 114583622, 17662237, 21529089, 5043136, 810120, 2599136, 156206, 280, 139296, 131072, 84371, 40971, 4162, 0, 2563, 136, 1282, 64, 260, 0, 12, 17, 26, 0, 4, 0, 0, 0]
theorem no53 : ¬Has g53 (2^g53.length-1) 5 := noFive _ (by decide)
#print axioms no53
-- second / 114, 170
def g54 : List Nat := [92555351, 2101822, 77607428, 42860800, 53084352, 17351496, 9437192, 2048, 2250812, 20490, 524292, 394453, 67777, 24609, 33824, 7616, 6168, 832, 517, 1025, 8, 57, 0, 113, 17, 0, 3, 0, 1, 0, 0]
theorem no54 : ¬Has g54 (2^g54.length-1) 5 := noFive _ (by decide)
#print axioms no54
-- second / 115, 165
def g55 : List Nat := [804998, 7, 262276, 154072, 63592, 192, 0, 4376, 0, 2, 594, 392, 395, 128, 1, 3, 8, 0, 1, 0, 0, 0]
theorem no55 : ¬Has g55 (2^g55.length-1) 5 := noFive _ (by decide)
#print axioms no55
-- second / 115, 166
def g56 : List Nat := [4160, 263, 4232, 1856, 176, 192, 192, 8, 15, 2, 21, 0, 1, 0, 0, 0]
theorem no56 : ¬Has g56 (2^g56.length-1) 5 := noFive _ (by decide)
#print axioms no56
-- second / 115, 168
def g57 : List Nat := [2129984, 1371152, 434560, 475680, 18576, 8512, 18440, 512, 2048, 2175, 469, 168, 773, 2, 86, 105, 28, 4, 0, 2, 0, 0, 0]
theorem no57 : ¬Has g57 (2^g57.length-1) 5 := noFive _ (by decide)
#print axioms no57
-- second / 115, 169
def g58 : List Nat := [20447232, 3129402, 22020149, 12652545, 2801856, 860680, 1074372, 164870, 12432, 2048, 1048, 32845, 34, 7314, 5480, 100, 760, 216, 366, 34, 8, 16, 0, 6, 0, 0, 0, 0]
theorem no58 : ¬Has g58 (2^g58.length-1) 5 := noFive _ (by decide)
#print axioms no58
-- second / 115, 170
def g59 : List Nat := [8651833, 4980736, 8521742, 1327109, 1048848, 156090, 229636, 418005, 149340, 19982, 25362, 5480, 8580, 2440, 608, 432, 136, 4, 9, 66, 20, 0, 7, 0, 0, 1, 0]
theorem no59 : ¬Has g59 (2^g59.length-1) 5 := noFive _ (by decide)
#print axioms no59
end Necessary
