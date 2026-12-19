import GapRegularTensorModels.Article

namespace GapRegularTensorModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,I,x⟩
  exact ((Representation.leftRegularTensorTrivialIsoFree (k := R) (G := G) I).toLinearEquiv).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,x⟩
  exact ((Representation.ofMulActionSubsingletonEquivTrivial R G Unit).toLinearEquiv).apply_symm_apply x⟩

end GapRegularTensorModels.Proofs
