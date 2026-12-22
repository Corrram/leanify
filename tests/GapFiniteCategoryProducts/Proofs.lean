import GapFiniteCategoryProducts.Article

namespace GapFiniteCategoryProducts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,F,⟨h⟩,x⟩
  exact (CategoryTheory.Limits.FintypeCat.productEquiv F).apply_symm_apply x⟩

end GapFiniteCategoryProducts.Proofs
