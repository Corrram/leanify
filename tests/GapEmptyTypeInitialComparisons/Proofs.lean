import GapEmptyTypeInitialComparisons.Article

namespace GapEmptyTypeInitialComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,h⟩
  exact (IsInitial.uniqueUpToIso h Limits.Types.isInitialPEmpty).hom_inv_id⟩

end GapEmptyTypeInitialComparisons.Proofs
