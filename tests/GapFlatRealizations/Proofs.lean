import GapFlatRealizations.Article

namespace GapFlatRealizations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, h, M, ⟨hm⟩, ⟨hf⟩, e⟩
  exact Module.Flat.toAlgebra_injective e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, h, M, ⟨hm⟩, ⟨hf⟩, e⟩
  intro x; exact (Module.Flat.submoduleAlgebraEquiv e).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, A, h, M, ⟨hm⟩, ⟨hf⟩, e⟩
  exact (Module.Flat.tensorSubmoduleAlgebraEquiv e).bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R, A, h, M, ⟨hm⟩, ⟨hf⟩, e, I⟩
  exact (Module.Flat.tensorSubmoduleAlgebraEquivMul e I).bijective⟩

end GapFlatRealizations.Proofs
