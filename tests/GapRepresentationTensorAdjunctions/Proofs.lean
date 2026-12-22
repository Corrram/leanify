import GapRepresentationTensorAdjunctions.Article

namespace GapRepresentationTensorAdjunctions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,B,C,x⟩
  exact (Rep.tensorHomEquiv A B C).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,A,B,C,x⟩
  exact (Rep.MonoidalClosed.linearHomEquiv A B C).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,A,B,C,x⟩
  exact (Rep.MonoidalClosed.linearHomEquivComm A B C).apply_symm_apply x⟩

end GapRepresentationTensorAdjunctions.Proofs
