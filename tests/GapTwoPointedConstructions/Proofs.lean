import GapTwoPointedConstructions.Article

namespace GapTwoPointedConstructions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,p,q⟩
  exact ⟨rfl,rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro x
  cases x <;> simp [TwoPointing.bool,TwoPointing.prop]⟩

end GapTwoPointedConstructions.Proofs
