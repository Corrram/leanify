import GapAdditiveEnvelopeIdentities.Article

namespace GapAdditiveEnvelopeIdentities.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,M,N,f⟩
  exact Category.id_comp (X := M) (Y := N) f⟩

end GapAdditiveEnvelopeIdentities.Proofs
