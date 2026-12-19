import GapPadicValuedModels.Article

namespace GapPadicValuedModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,⟨h⟩,x⟩
  exact (Padic.withValRingEquiv (p := p)).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨p,⟨h⟩,x⟩
  exact (Padic.withValUniformEquiv (p := p)).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨p,⟨h⟩,x⟩
  exact (PadicInt.withValIntegersRingEquiv (p := p)).apply_symm_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨p,⟨h⟩,x⟩
  exact (PadicInt.withValIntegersUniformEquiv (p := p)).apply_symm_apply x⟩

end GapPadicValuedModels.Proofs
