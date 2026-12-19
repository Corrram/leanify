import GapLocalConstantContinuity.Article

namespace GapLocalConstantContinuity.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,f⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro S
  exact Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro S
  exact Iso.inv_hom_id _⟩

end GapLocalConstantContinuity.Proofs
