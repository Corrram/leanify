import GapAddExtensionQuotients.Article

namespace GapAddExtensionQuotients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ N _ s x _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ N _ s x _
  exact ⟨x.2, rfl, AddGroupExtension.IsAddConj.refl x.1.2 x.2⟩⟩

end GapAddExtensionQuotients.Proofs
