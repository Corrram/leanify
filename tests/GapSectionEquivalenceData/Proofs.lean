import GapSectionEquivalenceData.Article

namespace GapSectionEquivalenceData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,J,F,G,h⟩
  exact congrArg (fun z => (⟨I,J,F,G,z⟩ : PairedSection)) ((Equiv.prodPiEquivSumPi F G).left_inv h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨d,y⟩
  exact congrArg (fun z => (⟨d,z⟩ : RangeImagePoint)) ((Equiv.ofLeftInverse d.f d.g d.law).right_inv y)⟩

end GapSectionEquivalenceData.Proofs
