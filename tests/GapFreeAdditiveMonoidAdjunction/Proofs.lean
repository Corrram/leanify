import GapFreeAdditiveMonoidAdjunction.Article

namespace GapFreeAdditiveMonoidAdjunction.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,x⟩
  exact (AddMonCat.adj.homEquiv X Y).apply_symm_apply x⟩

end GapFreeAdditiveMonoidAdjunction.Proofs
