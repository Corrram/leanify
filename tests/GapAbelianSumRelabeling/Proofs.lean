import GapAbelianSumRelabeling.Article

namespace GapAbelianSumRelabeling.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X Y d
  exact (FreeAbelianGroup.pure_seq (d.1 : X → Y) d.2).symm⟩

end GapAbelianSumRelabeling.Proofs
