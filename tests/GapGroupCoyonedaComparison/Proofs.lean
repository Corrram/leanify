import GapGroupCoyonedaComparison.Article

namespace GapGroupCoyonedaComparison.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y⟩
  exact ((AddCommGrpCat.preadditiveCoyonedaIso.app (Opposite.op X)).app Y).hom_inv_id⟩

end GapGroupCoyonedaComparison.Proofs
