import GapSymmetricPairs.Article

namespace GapSymmetricPairs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, s, h⟩
  exact congrArg (fun y => (⟨A, y⟩ : UnderlyingPairDatum)) (Sym2.diag_diagElem h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, P, s, ⟨h⟩⟩
  exact congrArg (fun y => (⟨A, y⟩ : UnderlyingPairDatum)) (Sym2.pmap_subtype_map_subtypeVal s h)⟩

end GapSymmetricPairs.Proofs
