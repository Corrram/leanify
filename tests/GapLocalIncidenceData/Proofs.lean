import GapLocalIncidenceData.Article

namespace GapLocalIncidenceData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ p
  apply Nat.cast_pos.mpr
  exact (@Fintype.card_pos_iff _ (p.1.2.2.2.1.sets p.1.2.2.2.2)).mpr ⟨p.2⟩⟩

end GapLocalIncidenceData.Proofs
