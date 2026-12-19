import GapLocalConstantFibers.Article

namespace GapLocalConstantFibers.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,f⟩
  exact Iso.inv_hom_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨Y,S,f,a⟩
  exact CompHausLike.LocallyConstant.incl_of_counitAppApp (S := S) (Y := Y.obj) f a⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨S,f,a⟩
  exact fun _ _ h => Subtype.ext h⟩

end GapLocalConstantFibers.Proofs
