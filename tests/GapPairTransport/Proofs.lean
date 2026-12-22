import GapPairTransport.Article

namespace GapPairTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,a,b,c,d,h⟩
  obtain ⟨e⟩ := h
  cases e
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,a,b,c,d,h⟩
  obtain ⟨e⟩ := h
  cases e
  rfl⟩

end GapPairTransport.Proofs
