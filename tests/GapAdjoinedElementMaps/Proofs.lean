import GapAdjoinedElementMaps.Article

namespace GapAdjoinedElementMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ L _ _ b x _
  exact congrArg (Sigma.mk x.1) ((IntermediateField.algHomAdjoinIntegralEquiv F (K := L) x.1.2.property).apply_symm_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ L _ _ b x _
  exact congrArg (Sigma.mk x.1) ((IntermediateField.algHomAdjoinIntegralEquiv F (K := L) x.1.2.property).symm_apply_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro F _ L _ _ b x _ h
  exact (congrArg (IntermediateField.RingHom.adjoinAlgebraMap (A := F) (C := L) x.1.2.val) h).trans (map_zero _)⟩

end GapAdjoinedElementMaps.Proofs
