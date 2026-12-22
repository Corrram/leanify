import GapAbsoluteRestrictionClasses.Article

namespace GapAbsoluteRestrictionClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ E _ x
  rfl⟩

end GapAbsoluteRestrictionClasses.Proofs
