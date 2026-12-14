import DyadicGRH.TwistPrincipalMain
import DyadicGRH.TwistAll

/-!
# Hypothesis-free additive-twist major-arc bound

`signedAdditiveGRH_grhLean : SignedAdditiveGRH`, from grh-lean's GRH for Dirichlet L-functions
(`LFunction_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`) and RH (`riemannHypothesis`).
-/

namespace DyadicGRH

theorem nonprincipalTwistBound_grhLean : NonprincipalTwistBound :=
  nonprincipalTwistBound_of_grh LFunction_eq_zero_re LFunction_ne_zero_of_half_lt_re

theorem signedAdditiveGRH_grhLean : SignedAdditiveGRH :=
  signedAdditiveGRH_of_twists nonprincipalTwistBound_grhLean principalTwistBound_grhLean

end DyadicGRH
