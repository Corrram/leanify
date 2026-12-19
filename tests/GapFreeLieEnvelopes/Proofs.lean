import GapFreeLieEnvelopes.Article

namespace GapFreeLieEnvelopes.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ x
  exact congrArg (fun z => (⟨x.1,z⟩ : FreeLieEnvelopePoint K)) ((FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra K x.1).symm_apply_apply x.2)⟩

end GapFreeLieEnvelopes.Proofs
