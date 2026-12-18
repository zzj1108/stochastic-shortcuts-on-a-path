import Families
set_option autoImplicit false
set_option maxHeartbeats 36000000
namespace LimitPath
noncomputable section
variable {a b p : ℝ}

theorem spacing_loss (ha : 0≤a) (ht : a<1/2) (hp : 0<p) (hq : p≤1/2) :
    braidC p p a ((1+a)/3-(1-2*a)/1000) < braidC p p a ((1+a)/3) := by
  have w : 0<1-2*a:=by linarith
  have t : 0≤1-2*p:=by linarith
  apply sub_pos.mp
  have z : 0<((1-2*a)/1000*(1/1000+
      793997/3600000*(2*a)^0*(1 - 2*a)^3*(2*p)^0*(1 - 2*p)^2+
      3183197/3600000*(2*a)^1*(1 - 2*a)^2*(2*p)^0*(1 - 2*p)^2+
      1247/750*(2*a)^2*(1 - 2*a)^1*(2*p)^0*(1 - 2*p)^2+
      999/1000*(2*a)^3*(1 - 2*a)^0*(2*p)^0*(1 - 2*p)^2+
      1950797/14400000*(2*a)^0*(1 - 2*a)^3*(2*p)^1*(1 - 2*p)^1+
      6653597/14400000*(2*a)^1*(1 - 2*a)^2*(2*p)^1*(1 - 2*p)^1+
      3779/2400*(2*a)^2*(1 - 2*a)^1*(2*p)^1*(1 - 2*p)^1+
      156/125*(2*a)^3*(1 - 2*a)^0*(2*p)^1*(1 - 2*p)^1+
      1724069/144000000*(2*a)^0*(1 - 2*a)^3*(2*p)^2*(1 - 2*p)^0+
      1166069/144000000*(2*a)^1*(1 - 2*a)^2*(2*p)^2*(1 - 2*p)^0+
      2961/8000*(2*a)^2*(1 - 2*a)^1*(2*p)^2*(1 - 2*p)^0+
      187/500*(2*a)^3*(1 - 2*a)^0*(2*p)^2*(1 - 2*p)^0)) :=by positivity
  convert z using 1
  unfold braidC symS symT symU lineS lineU pairSum charge part gain
  ring

theorem endpoint_loss (hb : 0<b) (ht : 3*b≤1) (hp : 0<p) (hq : p≤1/2) :
    braidC p p (b/10) b < braidC p p 0 b := by
  have w : 0≤1-3*b:=by linarith
  have t : 0≤1-2*p:=by linarith
  apply sub_pos.mp
  have z : 0<(b*(1/25+
      3/50*(3*b)^0*(1 - 3*b)^2*(2*p)^0*(1 - 2*p)^2+
      29/200*(3*b)^1*(1 - 3*b)^1*(2*p)^0*(1 - 2*p)^2+
      3601/54000*(3*b)^2*(1 - 3*b)^0*(2*p)^0*(1 - 2*p)^2+
      23/400*(3*b)^0*(1 - 3*b)^2*(2*p)^1*(1 - 2*p)^1+
      451/2400*(3*b)^1*(1 - 3*b)^1*(2*p)^1*(1 - 2*p)^1+
      20749/216000*(3*b)^2*(1 - 3*b)^0*(2*p)^1*(1 - 2*p)^1+
      3/800*(3*b)^0*(1 - 3*b)^2*(2*p)^2*(1 - 2*p)^0+
      83/1600*(3*b)^1*(1 - 3*b)^1*(2*p)^2*(1 - 2*p)^0+
      4579/144000*(3*b)^2*(1 - 3*b)^0*(2*p)^2*(1 - 2*p)^0)) :=by positivity
  convert z using 1
  unfold braidC symS symT symU lineS lineU pairSum charge part gain
  ring

#print axioms spacing_loss
#print axioms endpoint_loss
end
end LimitPath
