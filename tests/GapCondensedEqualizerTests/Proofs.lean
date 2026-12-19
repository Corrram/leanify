import GapCondensedEqualizerTests.Article

namespace GapCondensedEqualizerTests.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Presheaf CategoryTheory.regularTopology

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨F,h,e⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨F,h,e⟩
  rfl⟩

end GapCondensedEqualizerTests.Proofs
