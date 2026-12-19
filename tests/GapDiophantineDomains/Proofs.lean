import GapDiophantineDomains.Article

namespace GapDiophantineDomains.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro f h
  exact Dioph.dom_dioph h⟩

end GapDiophantineDomains.Proofs
