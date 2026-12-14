import Main
import DyadicGRH.TwistPrincipal

/-! `PrincipalTwistBound` with no hypotheses: RH from grh-lean's `riemannHypothesis`. -/

namespace DyadicGRH

theorem principalTwistBound_grhLean : PrincipalTwistBound :=
  principalTwistBound_of_RH riemannHypothesis

end DyadicGRH
