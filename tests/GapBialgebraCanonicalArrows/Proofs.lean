import GapBialgebraCanonicalArrows.Article

namespace GapBialgebraCanonicalArrows.Proofs
open Leanify.Types TensorProduct

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,a,I,h,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,a,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,A,a,x⟩
  let := a
  simp [MonoidAlgebra.liftGroupLikeBialgHom]⟩

end GapBialgebraCanonicalArrows.Proofs
