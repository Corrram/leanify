import GapAbelianSubobjectDualities.Article

namespace GapAbelianSubobjectDualities.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,x⟩
  exact ((Abelian.subobjectIsoSubobjectOp X).toEquiv).symm_apply_apply x⟩

end GapAbelianSubobjectDualities.Proofs
