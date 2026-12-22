import GapPresheafExtensionComparisons.Article

namespace GapPresheafExtensionComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,P⟩
  exact Category.comp_id _⟩

end GapPresheafExtensionComparisons.Proofs
