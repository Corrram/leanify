import GapPicardProducts.Article

namespace GapPicardProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, h, ⟨hf⟩, I, J⟩
  exact map_mul (Submodule.unitsToPic R A) I J⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, h, ⟨hf⟩, I, J⟩
  exact (Submodule.tensorEquivMul I J).bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, A, h, ⟨hf⟩, I⟩
  exact (Submodule.tensorInvEquiv I).bijective⟩

end GapPicardProducts.Proofs
