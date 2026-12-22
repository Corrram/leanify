import GapModuleLimitSymmetries.Article

namespace GapModuleLimitSymmetries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ I _ D x _
  rfl⟩

end GapModuleLimitSymmetries.Proofs
