import GapAffineSchemeDuality.Article

namespace GapAffineSchemeDuality.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X
  exact Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro R
  exact ⟨Scheme.ΓSpecIso R⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,h,k,f⟩
  rfl⟩

end GapAffineSchemeDuality.Proofs
