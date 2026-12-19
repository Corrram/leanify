import GapTransferRepresentativeValues.Article

namespace GapTransferRepresentativeValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ x
  exact Subgroup.transferTransversal_apply x.2.1 x.2.2⟩

end GapTransferRepresentativeValues.Proofs
