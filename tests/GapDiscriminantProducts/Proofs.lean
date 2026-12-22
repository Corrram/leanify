import GapDiscriminantProducts.Article

namespace GapDiscriminantProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro z
  exact ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨k,f,z⟩
  exact CuspForm.ofMulDiscriminant_apply f z⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨k,l,f,g,z⟩
  rfl⟩

end GapDiscriminantProducts.Proofs
