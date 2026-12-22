import GapDefinableComposition.Article

namespace GapDefinableComposition.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, M, s, I, n, A, g, f⟩ hg hf
  exact Set.DefinableFun.comp (L := L) (A := A) (f := f) (g := g) hg hf⟩

end GapDefinableComposition.Proofs
