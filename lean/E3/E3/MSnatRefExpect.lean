import E3.MSnatRefAssembly
import E3.MSnatRefMertens

/-!
# The reference-expectation piece of the fixed-gap middle sieve

The only external input is the dimension-one fundamental lemma for the beta sieve,
`BetaSieveFL`. The density bound, both finite gates, the graph losses, and the parameter
choices are proved in the imported modules.
-/

namespace E3.MS

lemma refDensity_proved : Ref.RefDensity := by
  obtain ⟨K,hK,h⟩ := refMertens_filter_bounds
  exact ⟨K,hK,fun P z hP w hw hwz => (h P w z hw hwz.le fun p hp =>
    ⟨(hP p hp).1,(hP p hp).2.le⟩).1⟩

/-- Reference expectation with error `η³ V(Q)` for the exact shared two-gate supports. -/
theorem refExpect_of_betaSieveFL (hFL : BetaSieveFL) : RefExpect :=
  refExpect_of_density hFL refDensity_proved

end E3.MS
