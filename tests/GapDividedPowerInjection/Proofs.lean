import GapDividedPowerInjection.Article

namespace GapDividedPowerInjection.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,I,J,f,d,h,g,b,n,x⟩
  change f ((DividedPowers.ofInjective I J f h.down d g.down b.down).dpow n x.val) = _
  simp only [DividedPowers.ofInjective, dite_eq_left x.property]
  exact (b.down n x.property).choose_spec.choose_spec⟩

end GapDividedPowerInjection.Proofs
