import GapUnramifiedTensorSections.Article

namespace GapUnramifiedTensorSections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, a, ⟨u⟩, ⟨e⟩, s⟩
  exact Algebra.FormallyUnramified.one_tmul_mul_elem s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, a, ⟨u⟩, ⟨e⟩, M, b, ⟨h⟩⟩
  exact Algebra.FormallyUnramified.comp_sec R S M⟩

end GapUnramifiedTensorSections.Proofs
