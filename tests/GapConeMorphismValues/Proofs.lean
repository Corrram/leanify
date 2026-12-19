import GapConeMorphismValues.Article

namespace GapConeMorphismValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  simp only [CochainComplex.mappingCone.ofHom_desc]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  simp only [CochainComplex.mappingCone.ofHom_lift]⟩

end GapConeMorphismValues.Proofs
