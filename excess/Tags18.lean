import States
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Audit18
abbrev Idx := Fin 10
def tag (i : Idx) : ℕ := (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then 0
    else 4)
   else (if i.val < 3 then 7
    else (if i.val < 4 then 20
     else 25)))
  else (if i.val < 7 then (if i.val < 6 then 69
    else 132)
   else (if i.val < 8 then 227
    else (if i.val < 9 then 324
     else 395))))
def decode (n : ℕ) : Idx × Idx × Idx :=
 (if n < 348 then (if n < 142 then (if n < 50 then (if n < 27 then (if n < 14 then (if n < 8 then (if n < 4 then (0,0,0) else (if n < 7 then (0,0,1) else (0,0,2)))
       else (if n < 11 then (0,1,1) else (if n < 12 then (0,1,2) else (1,1,1))))
      else (if n < 20 then (if n < 15 then (0,2,2) else (if n < 18 then (1,1,2) else (1,2,2)))
       else (if n < 24 then (if n < 21 then (0,0,3) else (2,2,2)) else (if n < 25 then (0,1,3) else (0,0,4)))))
     else (if n < 36 then (if n < 31 then (if n < 28 then (0,2,3) else (if n < 29 then (1,1,3) else (0,1,4)))
       else (if n < 33 then (if n < 32 then (1,2,3) else (0,2,4)) else (if n < 34 then (1,1,4) else (2,2,3))))
      else (if n < 44 then (if n < 39 then (1,2,4) else (if n < 40 then (2,2,4) else (0,3,3)))
       else (if n < 47 then (if n < 45 then (1,3,3) else (0,3,4)) else (if n < 49 then (2,3,3) else (1,3,4))))))
    else (if n < 89 then (if n < 70 then (if n < 57 then (if n < 52 then (0,4,4) else (if n < 54 then (2,3,4) else (1,4,4)))
       else (if n < 65 then (if n < 60 then (2,4,4) else (3,3,3)) else (if n < 69 then (3,3,4) else (0,0,5))))
      else (if n < 76 then (if n < 73 then (3,4,4) else (if n < 75 then (0,1,5) else (4,4,4)))
       else (if n < 80 then (if n < 77 then (0,2,5) else (1,1,5)) else (if n < 83 then (1,2,5) else (2,2,5)))))
     else (if n < 114 then (if n < 96 then (if n < 93 then (0,3,5) else (if n < 94 then (1,3,5) else (0,4,5)))
       else (if n < 101 then (if n < 98 then (2,3,5) else (1,4,5)) else (if n < 109 then (2,4,5) else (3,3,5))))
      else (if n < 136 then (if n < 119 then (3,4,5) else (if n < 132 then (4,4,5) else (0,0,6)))
       else (if n < 139 then (if n < 138 then (0,1,6) else (0,5,5)) else (if n < 140 then (0,2,6) else (1,1,6)))))))
   else (if n < 247 then (if n < 177 then (if n < 157 then (if n < 146 then (if n < 143 then (1,5,5) else (if n < 145 then (1,2,6) else (2,5,5)))
       else (if n < 152 then (2,2,6) else (if n < 156 then (0,3,6) else (1,3,6))))
      else (if n < 161 then (if n < 158 then (0,4,6) else (if n < 159 then (3,5,5) else (2,3,6)))
       else (if n < 164 then (if n < 163 then (1,4,6) else (4,5,5)) else (if n < 172 then (2,4,6) else (3,3,6)))))
     else (if n < 226 then (if n < 205 then (if n < 182 then (3,4,6) else (if n < 201 then (4,4,6) else (0,5,6)))
       else (if n < 208 then (if n < 207 then (1,5,6) else (5,5,5)) else (if n < 221 then (2,5,6) else (3,5,6))))
      else (if n < 234 then (if n < 227 then (4,5,6) else (if n < 231 then (0,0,7) else (0,1,7)))
       else (if n < 238 then (if n < 235 then (0,2,7) else (1,1,7)) else (if n < 241 then (1,2,7) else (2,2,7))))))
    else (if n < 289 then (if n < 267 then (if n < 254 then (if n < 251 then (0,3,7) else (if n < 252 then (1,3,7) else (0,4,7)))
       else (if n < 259 then (if n < 256 then (2,3,7) else (1,4,7)) else (if n < 264 then (2,4,7) else (0,6,6))))
      else (if n < 271 then (if n < 268 then (3,3,7) else (if n < 270 then (1,6,6) else (5,5,6)))
       else (if n < 277 then (if n < 272 then (2,6,6) else (3,4,7)) else (if n < 284 then (4,4,7) else (3,6,6)))))
     else (if n < 328 then (if n < 303 then (if n < 296 then (4,6,6) else (if n < 300 then (0,5,7) else (1,5,7)))
       else (if n < 321 then (if n < 316 then (2,5,7) else (3,5,7)) else (if n < 324 then (4,5,7) else (0,0,8))))
      else (if n < 333 then (if n < 331 then (0,1,8) else (if n < 332 then (0,2,8) else (1,1,8)))
       else (if n < 338 then (if n < 335 then (5,6,6) else (1,2,8)) else (if n < 344 then (2,2,8) else (0,3,8))))))))
  else (if n < 527 then (if n < 419 then (if n < 384 then (if n < 363 then (if n < 353 then (if n < 349 then (1,3,8) else (if n < 351 then (0,4,8) else (2,3,8)))
       else (if n < 356 then (1,4,8) else (if n < 359 then (2,4,8) else (0,6,7))))
      else (if n < 366 then (if n < 364 then (1,6,7) else (if n < 365 then (3,3,8) else (5,5,7)))
       else (if n < 374 then (if n < 369 then (2,6,7) else (3,4,8)) else (if n < 379 then (4,4,8) else (3,6,7)))))
     else (if n < 402 then (if n < 396 then (if n < 393 then (4,6,7) else (if n < 395 then (0,5,8) else (0,0,9)))
       else (if n < 399 then (if n < 397 then (6,6,6) else (1,5,8)) else (if n < 400 then (0,1,9) else (2,5,8))))
      else (if n < 409 then (if n < 403 then (0,2,9) else (if n < 406 then (1,1,9) else (1,2,9)))
       else (if n < 415 then (if n < 413 then (2,2,9) else (3,5,8)) else (if n < 418 then (0,3,9) else (4,5,8))))))
    else (if n < 462 then (if n < 440 then (if n < 424 then (if n < 420 then (1,3,9) else (if n < 422 then (0,4,9) else (2,3,9)))
       else (if n < 428 then (if n < 427 then (1,4,9) else (2,4,9)) else (if n < 435 then (5,6,7) else (3,3,9))))
      else (if n < 456 then (if n < 445 then (3,4,9) else (if n < 454 then (4,4,9) else (0,7,7)))
       else (if n < 460 then (if n < 458 then (0,6,8) else (1,7,7)) else (if n < 461 then (1,6,8) else (2,7,7)))))
     else (if n < 479 then (if n < 468 then (if n < 463 then (5,5,8) else (if n < 464 then (2,6,8) else (0,5,9)))
       else (if n < 474 then (if n < 471 then (1,5,9) else (2,5,9)) else (if n < 476 then (3,7,7) else (3,6,8))))
      else (if n < 489 then (if n < 481 then (4,7,7) else (if n < 484 then (4,6,8) else (3,5,9)))
       else (if n < 523 then (if n < 491 then (4,5,9) else (6,6,7)) else (if n < 525 then (5,7,7) else (5,6,8)))))))
   else (if n < 683 then (if n < 596 then (if n < 552 then (if n < 534 then (if n < 531 then (0,6,9) else (if n < 533 then (1,6,9) else (5,5,9)))
       else (if n < 547 then (2,6,9) else (if n < 551 then (3,6,9) else (0,7,8))))
      else (if n < 571 then (if n < 555 then (4,6,9) else (if n < 558 then (1,7,8) else (2,7,8)))
       else (if n < 586 then (if n < 576 then (3,7,8) else (4,7,8)) else (if n < 588 then (6,7,7) else (6,6,8)))))
     else (if n < 648 then (if n < 626 then (if n < 620 then (5,6,9) else (if n < 622 then (5,7,8) else (0,7,9)))
       else (if n < 642 then (if n < 629 then (1,7,9) else (2,7,9)) else (if n < 647 then (3,7,9) else (4,7,9))))
      else (if n < 659 then (if n < 652 then (0,8,8) else (if n < 655 then (1,8,8) else (2,8,8)))
       else (if n < 673 then (if n < 668 then (6,6,9) else (3,8,8)) else (if n < 681 then (4,8,8) else (7,7,7))))))
    else (if n < 797 then (if n < 744 then (if n < 719 then (if n < 691 then (6,7,8) else (if n < 717 then (5,7,9) else (5,8,8)))
       else (if n < 726 then (if n < 723 then (0,8,9) else (1,8,9)) else (if n < 739 then (2,8,9) else (3,8,9))))
      else (if n < 780 then (if n < 754 then (4,8,9) else (if n < 778 then (6,7,9) else (7,7,8)))
       else (if n < 790 then (if n < 788 then (6,8,8) else (5,8,9)) else (if n < 794 then (0,9,9) else (1,9,9)))))
     else (if n < 922 then (if n < 849 then (if n < 810 then (2,9,9) else (if n < 815 then (3,9,9) else (4,9,9)))
       else (if n < 859 then (if n < 851 then (7,7,9) else (6,8,9)) else (if n < 875 then (5,9,9) else (7,8,8))))
      else (if n < 1017 then (if n < 946 then (6,9,9) else (if n < 972 then (7,8,9) else (8,8,8)))
       else (if n < 1114 then (if n < 1043 then (7,9,9) else (8,8,9)) else (if n < 1185 then (8,9,9) else (9,9,9)))))))))
def ordered (i j k : Idx) : Idx × Idx × Idx :=
 if i≤j then (if j≤k then (i,j,k) else if i≤k then (i,k,j) else (k,i,j))
 else (if i≤k then (j,i,k) else if j≤k then (j,k,i) else (k,j,i))
theorem recover : ∀ i j k : Idx, decode (tag i + tag j + tag k) = ordered i j k := by decide +kernel
theorem small : ∀ i : Idx, tag i ≤ 395 := by decide +kernel
abbrev V := Idx → ℝ
def ev (v : V) (a : Idx × Idx × Idx) := v a.1 * v a.2.1 * v a.2.2
theorem valTag (v : V) (i j k : Idx) :
 ev v (decode (tag i + tag j + tag k)) = v i * v j * v k := by
 rw [recover]
 unfold ordered
 split_ifs <;> simp only [ev] <;> ring
end Audit18
end
end LimitPath
