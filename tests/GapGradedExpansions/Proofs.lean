import GapGradedExpansions.Article

namespace GapGradedExpansions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G, k, h, ⟨d⟩, ⟨hp⟩, ⟨hg⟩, f⟩
  exact ModularForm.qExpansionRingHom_apply hp hg k f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G, k, h, ⟨d⟩, ⟨hp⟩, ⟨hg⟩, f⟩
  exact ModularForm.qExpansionAlgHom_apply hp hg k f⟩

end GapGradedExpansions.Proofs
