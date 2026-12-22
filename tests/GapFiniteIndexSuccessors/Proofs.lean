import GapFiniteIndexSuccessors.Article

namespace GapFiniteIndexSuccessors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,i⟩
  exact ⟨Fin2.toFin_fz n, Fin2.toFin_fs i⟩⟩

end GapFiniteIndexSuccessors.Proofs
