import GapCharacterSubgroupModels.Article

namespace GapCharacterSubgroupModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,m,⟨u⟩,⟨h⟩,x⟩
  exact (IsCyclotomicExtension.Rat.subgroupGalEquivSubgroupChar m R ℂ).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,m,⟨u⟩,⟨h⟩,⟨g⟩,x⟩
  exact (IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar m R ℂ).symm_apply_apply x⟩

end GapCharacterSubgroupModels.Proofs
