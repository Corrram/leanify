import GapMonoOverPullbackComparisons.Article

namespace GapMonoOverPullbackComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,⟨h⟩⟩
  exact (MonoOver.pullbackId (X := X)).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,Z,f,g,⟨h⟩⟩
  exact (MonoOver.pullbackComp f g).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,f,⟨h⟩,⟨k⟩⟩
  exact (MonoOver.pullbackMapSelf f).hom_inv_id⟩

end GapMonoOverPullbackComparisons.Proofs
