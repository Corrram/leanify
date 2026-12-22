import GapConeCochainComponents.Article

namespace GapConeCochainComponents.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  simp only [CochainComplex.mappingCone.inr_descCochain]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  simp only [CochainComplex.mappingCocone.inr_comp_descCochain]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ x
  simp only [CochainComplex.mappingCone.liftCochain_snd]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _ x
  simp only [CochainComplex.mappingCocone.liftCochain_comp_snd]⟩

end GapConeCochainComponents.Proofs
