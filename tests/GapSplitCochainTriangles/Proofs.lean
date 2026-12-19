import GapSplitCochainTriangles.Article

namespace GapSplitCochainTriangles.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, S⟩
  intro b
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, S⟩
  intro b
  exact (CochainComplex.trianglehOfDegreewiseSplitRotateRotateIso S b).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, S⟩
  exact CochainComplex.mappingCone.inr_descShortComplex S⟩

end GapSplitCochainTriangles.Proofs
