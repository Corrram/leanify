import GapLinearizedPermutationRepresentations.Article

namespace GapLinearizedPermutationRepresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,X,x⟩
  exact ((Representation.linearizeTrivialIso R G X).toLinearEquiv).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,X,a,x⟩
  exact ((Representation.linearizeOfMulActionIso R G X).toLinearEquiv).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,n,x⟩
  exact ((Representation.linearizeDiagonalEquiv R G n).toLinearEquiv).apply_symm_apply x⟩

end GapLinearizedPermutationRepresentations.Proofs
