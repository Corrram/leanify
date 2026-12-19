import GapElementarySignatureInterpretations.Article

namespace GapElementarySignatureInterpretations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G⟩
  intro x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,o⟩
  intro x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,a⟩
  intro x z
  exact ⟨rfl,rfl,rfl⟩⟩

end GapElementarySignatureInterpretations.Proofs
