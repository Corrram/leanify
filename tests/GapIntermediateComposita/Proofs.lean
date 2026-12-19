import GapIntermediateComposita.Article

namespace GapIntermediateComposita.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ E _ _ d b _ i
  exact IntermediateField.LinearDisjoint.basisOfBasisLeft_apply b.1.property.1 b.1.property.2 b.2.2 i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ E _ _ d b _ i
  exact IntermediateField.LinearDisjoint.basisOfBasisRight_apply b.1.property.1 b.1.property.2 b.2.2 i⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro F _ E _ _ d
  exact IntermediateField.LinearDisjoint.inf_eq_bot d.property.1⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro F _ E _ _ _ K
  exact_mod_cast IntermediateField.relfinrank_self K⟩

end GapIntermediateComposita.Proofs
