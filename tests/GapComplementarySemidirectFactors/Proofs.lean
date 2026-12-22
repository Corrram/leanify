import GapComplementarySemidirectFactors.Article

namespace GapComplementarySemidirectFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ x a b h
  rw [h.1,h.2]
  rfl⟩

end GapComplementarySemidirectFactors.Proofs
