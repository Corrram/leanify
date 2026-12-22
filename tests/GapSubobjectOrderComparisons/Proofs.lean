import GapSubobjectOrderComparisons.Article

namespace GapSubobjectOrderComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,A,x⟩
  exact ((Subobject.subobjectOrderIso A).toEquiv).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,x⟩
  exact ((Types.subobjectEquivSet X).toEquiv).apply_symm_apply x⟩

end GapSubobjectOrderComparisons.Proofs
