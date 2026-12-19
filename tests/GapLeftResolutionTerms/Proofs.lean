import GapLeftResolutionTerms.Article

namespace GapLeftResolutionTerms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  simp only [CategoryTheory.Iso.hom_inv_id]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  simp only [CategoryTheory.Iso.hom_inv_id]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ x
  simp only [CategoryTheory.Iso.hom_inv_id]⟩

end GapLeftResolutionTerms.Proofs
