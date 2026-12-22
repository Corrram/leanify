import GapBoundedBelowQuasi.Article

namespace GapBoundedBelowQuasi.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  exact HomotopyCategory.Plus.quasiIso_iff C x.2.2⟩

end GapBoundedBelowQuasi.Proofs
