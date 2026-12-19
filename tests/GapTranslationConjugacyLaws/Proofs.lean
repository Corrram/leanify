import GapTranslationConjugacyLaws.Article

namespace GapTranslationConjugacyLaws.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d
  exact AddConstEquiv.symm_apply_apply d.2.2.1 d.2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ d
  exact AddConstEquiv.symm_apply_apply d.2.2.1 d.2.2.2⟩

end GapTranslationConjugacyLaws.Proofs
