import GapDerivedInclusionIdentities.Article

namespace GapDerivedInclusionIdentities.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,d,X⟩
  exact (DerivedCategory.Minus.ι (C := C)).map_id X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,d,X⟩
  exact (DerivedCategory.Bounded.ι (C := C)).map_id X⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,d,X,n⟩
  exact DerivedCategory.Plus.isGE_ι_obj_iff X n⟩

end GapDerivedInclusionIdentities.Proofs
