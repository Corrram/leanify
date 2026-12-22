import GapRelationIdealQuotients.Article

namespace GapRelationIdealQuotients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  exact congrArg (fun z => (⟨x.1,z⟩ : RelationIdealClass R)) ((RingQuot.ringQuotEquivIdealQuotient x.1).apply_symm_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  exact congrArg (fun z => (⟨x.1,z⟩ : RelationIdealClass R)) ((RingQuot.ringQuotEquivIdealQuotient x.1).apply_symm_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x
  rfl⟩

end GapRelationIdealQuotients.Proofs
