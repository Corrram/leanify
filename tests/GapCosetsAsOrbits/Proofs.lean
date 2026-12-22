import GapCosetsAsOrbits.Article

namespace GapCosetsAsOrbits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ x
  exact congrArg (fun y : G => (⟨x.1, Quotient.mk (MulAction.orbitRel x.1 G) y⟩ : MulMarkedCosetOrbit G)) (mul_one (x.2⁻¹))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ x
  exact congrArg (fun y : G => (⟨x.1, Quotient.mk (AddAction.orbitRel x.1 G) y⟩ : AddMarkedCosetOrbit G)) (add_zero (-x.2))⟩

end GapCosetsAsOrbits.Proofs
