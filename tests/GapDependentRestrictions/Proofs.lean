import GapDependentRestrictions.Article

namespace GapDependentRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, B, b, s, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I, B, b, p, x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨I, B, b, x⟩
  exact congrArg (fun y => (⟨I, B, b, y⟩ : SupportedSectionEntry)) (DFinsupp.ext fun _ => rfl)⟩

end GapDependentRestrictions.Proofs
