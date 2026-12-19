import GapMonoOverTopPullbacks.Article

namespace GapMonoOverTopPullbacks.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,⟨k⟩⟩
  exact (MonoOver.pullbackTop f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,f,⟨h⟩,⟨k⟩⟩
  exact (MonoOver.pullbackSelf f).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,f,⟨h⟩,⟨k⟩⟩
  exact Subsingleton.elim _ _⟩

end GapMonoOverTopPullbacks.Proofs
