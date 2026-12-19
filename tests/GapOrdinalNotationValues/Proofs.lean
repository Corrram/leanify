import GapOrdinalNotationValues.Article

namespace GapOrdinalNotationValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨e,n,a⟩
  exact ⟨ONote.repr_zero, ONote.omega0_le_oadd e n a⟩⟩

end GapOrdinalNotationValues.Proofs
