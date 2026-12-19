import GapGradedTranslations.Article

namespace GapGradedTranslations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact ComplexShape.Embedding.r_eq_some (ComplexShape.embeddingUp'Add D.1 D.2.1) rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact ComplexShape.Embedding.r_eq_some (ComplexShape.embeddingDown'Add D.1 D.2.1) rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D
  exact ComplexShape.Embedding.r_eq_some ComplexShape.embeddingUpIntDownInt rfl⟩

end GapGradedTranslations.Proofs
