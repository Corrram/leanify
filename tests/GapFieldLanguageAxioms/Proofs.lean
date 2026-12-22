import GapFieldLanguageAxioms.Article

namespace GapFieldLanguageAxioms.Proofs
open Leanify.Types FirstOrder.Language FirstOrder.Ring
local instance : CompatibleRing ℚ := compatibleRingOfRing ℚ

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro a
  exact FirstOrder.Field.FieldAxiom.realize_toSentence_iff_toProp a⟩

end GapFieldLanguageAxioms.Proofs
