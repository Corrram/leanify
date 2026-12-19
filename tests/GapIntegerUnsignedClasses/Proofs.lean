import GapIntegerUnsignedClasses.Article

namespace GapIntegerUnsignedClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact associatesIntEquivNat.symm_apply_apply D⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact associatesIntEquivNat.apply_symm_apply D⟩

end GapIntegerUnsignedClasses.Proofs
