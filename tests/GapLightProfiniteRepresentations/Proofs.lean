import GapLightProfiniteRepresentations.Article

namespace GapLightProfiniteRepresentations.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  exact lightProfiniteToLightCondSetFullyFaithful.preimage_map f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro S
  exact Iso.hom_inv_id _⟩

end GapLightProfiniteRepresentations.Proofs
