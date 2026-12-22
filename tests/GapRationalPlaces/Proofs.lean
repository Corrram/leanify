import GapRationalPlaces.Article

namespace GapRationalPlaces.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨⟨p, hp⟩, n⟩
  let _ : Fact p.Prime := ⟨hp⟩
  exact Rat.AbsoluteValue.padic_le_one p n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨⟨p, hp⟩, n⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K, f, w, ⟨h⟩, a⟩
  exact NumberField.InfinitePlace.norm_embedding_of_isReal h a⟩

end GapRationalPlaces.Proofs
