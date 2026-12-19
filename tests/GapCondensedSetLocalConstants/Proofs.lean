import GapCondensedSetLocalConstants.Article

namespace GapCondensedSetLocalConstants.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,g⟩
  exact CondensedSet.LocallyConstant.functorFullyFaithful.preimage_map g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,g⟩
  exact CondensedSet.LocallyConstant.iso.hom.naturality g⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,g⟩
  exact (CondensedMod.LocallyConstant.fullyFaithfulFunctor (ULift.{1} ℤ)).preimage_map g⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro S
  exact Iso.hom_inv_id _⟩

end GapCondensedSetLocalConstants.Proofs
