import GapLightCondSetLocalConstants.Article

namespace GapLightCondSetLocalConstants.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,g⟩
  exact LightCondSet.LocallyConstant.functorFullyFaithful.preimage_map g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,g⟩
  exact LightCondSet.LocallyConstant.iso.hom.naturality g⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,g⟩
  exact (LightCondMod.LocallyConstant.fullyFaithfulFunctor ℤ).preimage_map g⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro S
  exact Iso.hom_inv_id _⟩

end GapLightCondSetLocalConstants.Proofs
