import GapRingQuotientTransport.Article

namespace GapRingQuotientTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ x
  exact congrArg (fun z => (⟨x.2.1,z⟩ : RingQuotClassData A)) ((RingQuot.equivQuotEquiv x.1.toRingEquiv x.2.1).symm_apply_apply x.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ x
  exact congrArg (fun z => (⟨x.2.1,z⟩ : RingQuotClassData A)) ((RingQuot.algEquivQuotAlgEquiv x.1 x.2.1).symm_apply_apply x.2.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ A _ _ ⟨f,r,z⟩
  simp only [RingQuot.equivQuotEquiv, RingQuot.algEquivQuotAlgEquiv, RingQuot.liftAlgHom_def, RingQuot.preLiftAlgHom_def, RingQuot.mkAlgHom_def]
  rfl⟩

end GapRingQuotientTransport.Proofs
