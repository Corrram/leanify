import GapNaturalTransformationSums.Article

namespace GapNaturalTransformationSums.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,F,G,X,x,y⟩
  exact map_add (NatTrans.appHom (F := F) (G := G) X) x y⟩

end GapNaturalTransformationSums.Proofs
