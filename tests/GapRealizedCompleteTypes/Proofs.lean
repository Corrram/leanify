import GapRealizedCompleteTypes.Article

namespace GapRealizedCompleteTypes.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,T,M,v⟩
  exact ⟨v,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,T,M,v,φ⟩
  change Formula.equivSentence φ ∈ T.typeOf v ↔ _
  simp [Theory.CompleteType.mem_typeOf]⟩

end GapRealizedCompleteTypes.Proofs
