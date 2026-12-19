import GapBrutalTruncationSquares.Article

namespace GapBrutalTruncationSquares.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  let := x.a
  exact congrArg (fun y => (⟨_,_,y⟩ : Leanify.Types.ArrowsOf C)) (HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom x.f x.e (i := x.j) rfl)⟩

end GapBrutalTruncationSquares.Proofs
