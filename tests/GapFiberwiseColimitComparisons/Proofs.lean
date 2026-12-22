import GapFiberwiseColimitComparisons.Article

namespace GapFiberwiseColimitComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F⟩
  exact (fiberwiseColimCompColimIso (F := F) (H := Type)).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,G,X,Y,f⟩
  exact (natTransIntoForgetCompFiberwiseColimit G).naturality f⟩

end GapFiberwiseColimitComparisons.Proofs
