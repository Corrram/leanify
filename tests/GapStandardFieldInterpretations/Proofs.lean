import GapStandardFieldInterpretations.Article

namespace GapStandardFieldInterpretations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k⟩
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  exact ⟨FirstOrder.Field.FieldAxiom.toProp_of_model .addAssoc, FirstOrder.Field.FieldAxiom.toProp_of_model .zeroAdd, FirstOrder.Field.FieldAxiom.toProp_of_model .negAddCancel, FirstOrder.Field.FieldAxiom.toProp_of_model .mulAssoc, FirstOrder.Field.FieldAxiom.toProp_of_model .mulComm, FirstOrder.Field.FieldAxiom.toProp_of_model .oneMul, FirstOrder.Field.FieldAxiom.toProp_of_model .existsInv, FirstOrder.Field.FieldAxiom.toProp_of_model .leftDistrib, FirstOrder.Field.FieldAxiom.toProp_of_model .existsPairNE⟩⟩

end GapStandardFieldInterpretations.Proofs
