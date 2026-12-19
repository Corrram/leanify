import GapFilterImages.Article

namespace GapFilterImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,C,f,g,m⟩
  exact congrArg (Sigma.mk C) (Filter.map_prod_eq_map₂ m f g).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,f,g⟩
  exact congrArg (Sigma.mk B) (Filter.pure_seq_eq_map g f)⟩

end GapFilterImages.Proofs
