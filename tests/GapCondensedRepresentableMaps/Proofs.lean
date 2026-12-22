import GapCondensedRepresentableMaps.Article

namespace GapCondensedRepresentableMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,h⟩
  exact ⟨compHausToCondensed.preimage h, compHausToCondensed.map_preimage h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,h⟩
  exact ⟨(profiniteToCompHaus ⋙ compHausToCondensed).preimage h, (profiniteToCompHaus ⋙ compHausToCondensed).map_preimage h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,h⟩
  exact ⟨(Stonean.toCompHaus ⋙ compHausToCondensed).preimage h, (Stonean.toCompHaus ⋙ compHausToCondensed).map_preimage h⟩⟩

end GapCondensedRepresentableMaps.Proofs
