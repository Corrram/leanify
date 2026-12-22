import GapUniquenessOfExtremaOperators.Article

namespace GapUniquenessOfExtremaOperators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h⟩
  intro f u s
  let := h
  exact (u s).unique (isGLB_sInf s)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,h⟩
  intro f u s
  let := h
  exact (u s).unique (isLUB_sSup s)⟩

end GapUniquenessOfExtremaOperators.Proofs
