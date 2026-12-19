import GapPerfectRingLifts.Article

namespace GapPerfectRingLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p, ⟨q⟩, R, S, P, ⟨r⟩, ⟨s⟩, ⟨t⟩, ⟨a⟩, ⟨b⟩, π, ⟨h⟩, f⟩
  exact (PerfectionMap.lift p R S P π h).symm_apply_apply f⟩

end GapPerfectRingLifts.Proofs
