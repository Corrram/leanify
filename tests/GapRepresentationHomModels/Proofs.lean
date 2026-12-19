import GapRepresentationHomModels.Article

namespace GapRepresentationHomModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,B,x⟩
  exact (Rep.homEquiv (A := A) (B := B)).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,A,B,x⟩
  exact (Rep.homLinearEquiv A B).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,A,B,f⟩
  rfl⟩

end GapRepresentationHomModels.Proofs
