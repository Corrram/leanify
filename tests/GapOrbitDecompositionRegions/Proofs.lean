import GapOrbitDecompositionRegions.Article

namespace GapOrbitDecompositionRegions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ X d
  let := d.1; exact MulAction.orbitRel.Quotient.orbit_eq_orbit_out (MulAction.selfEquivSigmaOrbits' G X d.2).1 Quotient.out_eq'⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ X d
  let := d.1; exact AddAction.orbitRel.Quotient.orbit_eq_orbit_out (AddAction.selfEquivSigmaOrbits' G X d.2).1 Quotient.out_eq'⟩

end GapOrbitDecompositionRegions.Proofs
