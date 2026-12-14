import Scale
import Wide
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Ladder
theorem in_first {t x : ℝ} (h : 6≤t) (l : 0≤x) (r : x≤8/5) :
    0<q_inward t x := by
  let u := t-6
  have hu : 0≤u := sub_nonneg.mpr h
  let a : ℝ := 13*u^2+135*u+338
  have ha : 0<a := by unfold a;positivity
  let b : ℝ := 34*u^2+1518*u/5+2932/5
  have hb : 0<b := by unfold b;positivity
  let c : ℝ := 461*u^2/25+2871*u/25+194/25
  have hc : 0<c := by unfold c;positivity
  let y := 8/5-x
  let z := x-0
  have hy : 0≤y := sub_nonneg.mpr r
  have hz : 0≤z := sub_nonneg.mpr l
  have eq : ((8/5:ℝ)-0)^2*(q_inward t x)=a*y^2+b*y*z+c*z^2 := by
    unfold a b c y z u q_inward;ring
  have p : 0<a*y^2+b*y*z+c*z^2 := by
    rcases hy.eq_or_lt with i|i
    · have m : 0<z := by unfold y at i;unfold z;linarith
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) (by positivity)
  rw [← eq] at p
  exact pos_of_mul_pos_right p (sq_nonneg _)

theorem slide_middle {t x : ℝ} (h : 6≤t) (l : 8/5≤x) (r : x≤13) :
    0<q_slide t x := by
  let u := t-6
  have hu : 0≤u := sub_nonneg.mpr h
  let a : ℝ := 6*u^2/5+172*u/25+32/25
  have ha : 0<a := by unfold a;positivity
  let b : ℝ := 411*u^2/5+4549*u/5+12644/5
  have hb : 0<b := by unfold b;positivity
  let c : ℝ := 81*u^2+643*u+968
  have hc : 0<c := by unfold c;positivity
  let y := 13-x
  let z := x-8/5
  have hy : 0≤y := sub_nonneg.mpr r
  have hz : 0≤z := sub_nonneg.mpr l
  have eq : ((13:ℝ)-8/5)^2*(q_slide t x)=a*y^2+b*y*z+c*z^2 := by
    unfold a b c y z u q_slide;ring
  have p : 0<a*y^2+b*y*z+c*z^2 := by
    rcases hy.eq_or_lt with i|i
    · have m : 0<z := by unfold y at i;unfold z;linarith
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) (by positivity)
  rw [← eq] at p
  exact pos_of_mul_pos_right p (sq_nonneg _)

theorem out_last {t x : ℝ} (h : 4≤t) (l : 13≤x) :
    0<q_outward t x := by
  let u := t-4
  have hu : 0≤u := sub_nonneg.mpr h
  let a : ℝ := 91*u^2+463*u+58
  have ha : 0<a := by unfold a;positivity
  let b : ℝ := 21*u^2+135*u+152
  have hb : 0<b := by unfold b;positivity
  let c : ℝ := u^2+7*u+10
  have hc : 0<c := by unfold c;positivity
  have eq : q_outward t x=a+b*(x-13)+c*(x-13)^2 := by
    unfold a b c u q_outward;ring
  rw [eq]
  have m : 0≤x-13 := sub_nonneg.mpr l
  positivity

theorem b_first {t x : ℝ} (h : 21≤t) (l : 0≤x) (r : x≤2) :
    0<q_inward t x-q_slide t x := by
  let u := t-21
  have hu : 0≤u := sub_nonneg.mpr h
  let a : ℝ := 23*u^2+949*u+9782
  have ha : 0<a := by unfold a;positivity
  let b : ℝ := 42*u^2+1650*u+16112
  have hb : 0<b := by unfold b;positivity
  let c : ℝ := 15*u^2+505*u+3962
  have hc : 0<c := by unfold c;positivity
  let y := 2-x
  let z := x-0
  have hy : 0≤y := sub_nonneg.mpr r
  have hz : 0≤z := sub_nonneg.mpr l
  have eq : ((2:ℝ)-0)^2*(q_inward t x-q_slide t x)=a*y^2+b*y*z+c*z^2 := by
    unfold a b c y z u q_inward q_slide;ring
  have p : 0<a*y^2+b*y*z+c*z^2 := by
    rcases hy.eq_or_lt with i|i
    · have m : 0<z := by unfold y at i;unfold z;linarith
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) (by positivity)
  rw [← eq] at p
  exact pos_of_mul_pos_right p (sq_nonneg _)

theorem b_middle {t x : ℝ} (h : 21≤t) (l : 2≤x) (r : x≤49/4) :
    0<q_twice t x-q_slide t x := by
  let u := t-21
  have hu : 0≤u := sub_nonneg.mpr h
  let a : ℝ := 8*u^2+230*u+1302
  have ha : 0<a := by unfold a;positivity
  let b : ℝ := 433*u^2/4+14509*u/4+28393
  have hb : 0<b := by unfold b;positivity
  let c : ℝ := 401*u^2/4+4273*u/2+3241/8
  have hc : 0<c := by unfold c;positivity
  let y := 49/4-x
  let z := x-2
  have hy : 0≤y := sub_nonneg.mpr r
  have hz : 0≤z := sub_nonneg.mpr l
  have eq : ((49/4:ℝ)-2)^2*(q_twice t x-q_slide t x)=a*y^2+b*y*z+c*z^2 := by
    unfold a b c y z u q_twice q_slide;ring
  have p : 0<a*y^2+b*y*z+c*z^2 := by
    rcases hy.eq_or_lt with i|i
    · have m : 0<z := by unfold y at i;unfold z;linarith
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) (by positivity)
  rw [← eq] at p
  exact pos_of_mul_pos_right p (sq_nonneg _)

theorem b_last {t x : ℝ} (h : 21≤t) (l : 49/4≤x) :
    0<q_outward t x-q_slide t x := by
  let u := t-21
  have hu : 0≤u := sub_nonneg.mpr h
  let a : ℝ := u^2/16+859*u/16+3101/4
  have ha : 0<a := by unfold a;positivity
  let b : ℝ := 25*u^2/2+1083*u/2+5808
  have hb : 0<b := by unfold b;positivity
  let c : ℝ := u^2+43*u+460
  have hc : 0<c := by unfold c;positivity
  have eq : q_outward t x-q_slide t x=a+b*(x-49/4)+c*(x-49/4)^2 := by
    unfold a b c u q_outward q_slide;ring
  rw [eq]
  have m : 0≤x-49/4 := sub_nonneg.mpr l
  positivity

theorem end_slide {t x : ℝ} (h : 4≤t) (l : 2≤x) (r : x≤13) :
    0<q_slide t x := by
  let u := t-4
  have hu : 0≤u := sub_nonneg.mpr h
  let a : ℝ := 4*u^2+22*u+28
  have ha : 0<a := by unfold a;positivity
  let b : ℝ := 85*u^2+583*u+1002
  have hb : 0<b := by unfold b;positivity
  let c : ℝ := 81*u^2+319*u+6
  have hc : 0<c := by unfold c;positivity
  let y := 13-x
  let z := x-2
  have hy : 0≤y := sub_nonneg.mpr r
  have hz : 0≤z := sub_nonneg.mpr l
  have eq : ((13:ℝ)-2)^2*(q_slide t x)=a*y^2+b*y*z+c*z^2 := by
    unfold a b c y z u q_slide;ring
  have p : 0<a*y^2+b*y*z+c*z^2 := by
    rcases hy.eq_or_lt with i|i
    · have m : 0<z := by unfold y at i;unfold z;linarith
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) (by positivity)
  rw [← eq] at p
  exact pos_of_mul_pos_right p (sq_nonneg _)

theorem wfirst {t x : ℝ} (h : 100≤t) (l : 0≤x) (r : x≤2) :
    0<q_low t x-1800*t^3*(1+x)^2 := by
  let u := t-100
  have hu : 0≤u := sub_nonneg.mpr h
  let a : ℝ := 117020*u^3+35104059*u^2+3510211783*u+117000588300
  have ha : 0<a := by unfold a;positivity
  let b : ℝ := 304216*u^3+91252236*u^2+9123967628*u+304090402800
  have hb : 0<b := by unfold b;positivity
  let c : ℝ := 125316*u^3+37580313*u^2+3756583005*u+125171170500
  have hc : 0<c := by unfold c;positivity
  let y := 2-x
  let z := x-0
  have hy : 0≤y := sub_nonneg.mpr r
  have hz : 0≤z := sub_nonneg.mpr l
  have eq : ((2:ℝ)-0)^2*(q_low t x-1800*t^3*(1+x)^2)=a*y^2+b*y*z+c*z^2 := by
    unfold a b c y z u q_low;ring
  have p : 0<a*y^2+b*y*z+c*z^2 := by
    rcases hy.eq_or_lt with i|i
    · have m : 0<z := by unfold y at i;unfold z;linarith
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) (by positivity)
  rw [← eq] at p
  exact pos_of_mul_pos_right p (sq_nonneg _)

theorem wmiddle {t x : ℝ} (h : 100≤t) (l : 2≤x) (r : x≤16) :
    0<q_mid t x-1800*t^3*(1+x)^2 := by
  let u := t-100
  have hu : 0≤u := sub_nonneg.mpr h
  let a : ℝ := 45286*u^3+13568514*u^2+1355122292*u+45113089200
  have ha : 0<a := by unfold a;positivity
  let b : ℝ := 984584*u^3+295246464*u^2+29511768172*u+983296177200
  have hb : 0<b := by unfold b;positivity
  let c : ℝ := 116098*u^3+34858482*u^2+3488751692*u+116388349200
  have hc : 0<c := by unfold c;positivity
  let y := 16-x
  let z := x-2
  have hy : 0≤y := sub_nonneg.mpr r
  have hz : 0≤z := sub_nonneg.mpr l
  have eq : ((16:ℝ)-2)^2*(q_mid t x-1800*t^3*(1+x)^2)=a*y^2+b*y*z+c*z^2 := by
    unfold a b c y z u q_mid;ring
  have p : 0<a*y^2+b*y*z+c*z^2 := by
    rcases hy.eq_or_lt with i|i
    · have m : 0<z := by unfold y at i;unfold z;linarith
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) (by positivity)
  rw [← eq] at p
  exact pos_of_mul_pos_right p (sq_nonneg _)

theorem wlast {t x : ℝ} (h : 100≤t) (l : 16≤x) :
    0<q_high t x-1800*t^3*(1+x)^2 := by
  let u := t-100
  have hu : 0≤u := sub_nonneg.mpr h
  let a : ℝ := 125460*u^3+37806747*u^2+3797548521*u+127147382100
  have ha : 0<a := by unfold a;positivity
  let b : ℝ := 75490*u^3+22672692*u^2+2269838504*u+75746930400
  have hb : 0<b := by unfold b;positivity
  let c : ℝ := 3710*u^3+1113954*u^2+111490810*u+3719541000
  have hc : 0<c := by unfold c;positivity
  have eq : q_high t x-1800*t^3*(1+x)^2=a+b*(x-16)+c*(x-16)^2 := by
    unfold a b c u q_high;ring
  rw [eq]
  have m : 0≤x-16 := sub_nonneg.mpr l
  positivity

end Ladder
