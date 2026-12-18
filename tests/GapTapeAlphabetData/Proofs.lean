import GapTapeAlphabetData.Article

namespace GapTapeAlphabetData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro s
  exact Computability.Γ'.proxyTypeEquiv.apply_symm_apply s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro s
  exact Computability.Γ'.proxyTypeEquiv.symm_apply_apply s⟩

end GapTapeAlphabetData.Proofs
