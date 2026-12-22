import GapCyclicRepresentationCoinvariants.Article

namespace GapCyclicRepresentationCoinvariants.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,t,z,⟨h⟩,x⟩
  exact (Representation.FiniteCyclicGroup.coinvariantsEquiv A.ρ z h).symm_apply_apply x⟩

end GapCyclicRepresentationCoinvariants.Proofs
