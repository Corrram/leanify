import GapTeichmullerLifts.Article

namespace GapTeichmullerLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, I, p, ⟨hp⟩, ⟨hc⟩, ⟨ha⟩, x⟩
  exact Perfection.mk_teichmuller x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, I, p, ⟨hp⟩, ⟨hc⟩, ⟨ha⟩, x⟩
  exact Perfection.mk_teichmuller₀ x⟩

end GapTeichmullerLifts.Proofs
