import GapChainsOfFieldLifts.Article

namespace GapChainsOfFieldLifts.Proofs
open Leanify.Types
open Polynomial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,L,l,b,E,m,c,S,⟨a⟩,⟨b₁⟩,⟨h⟩,⟨w⟩⟩
  exact IntermediateField.Lifts.union_isExtendible S h w⟩

end GapChainsOfFieldLifts.Proofs
