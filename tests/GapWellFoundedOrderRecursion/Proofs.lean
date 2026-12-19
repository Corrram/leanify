import GapWellFoundedOrderRecursion.Article

namespace GapWellFoundedOrderRecursion.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,x⟩
  intro w F
  exact ⟨WellFoundedLT.fix_eq (motive := fun _ => ℕ) F x, fun y => Iff.rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l,x⟩
  intro w F
  exact ⟨WellFoundedGT.fix_eq (motive := fun _ => ℕ) F x, fun y => Iff.rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,l,x⟩
  intro w y
  rfl⟩

end GapWellFoundedOrderRecursion.Proofs
