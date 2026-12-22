import GapLanguageTranslations.Article

namespace GapLanguageTranslations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, M, f, A, x⟩
  simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, M, f, A, n, x⟩
  simp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L, M, f, A, x⟩
  simp [FirstOrder.Language.LHom.onFormula]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨L, M, f, x⟩
  simp [FirstOrder.Language.LHom.onSentence, FirstOrder.Language.LHom.onFormula]⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨L, M, f, x⟩
  simp [FirstOrder.Language.LHom.onTheory, FirstOrder.Language.LHom.onSentence, FirstOrder.Language.LHom.onFormula]⟩

end GapLanguageTranslations.Proofs
