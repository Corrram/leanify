import GapSpectralComponents.Article

namespace GapSpectralComponents.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact JBSpectralClopenEquiv.apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact JBProductSpectraEquiv.symm_apply_apply x⟩

end GapSpectralComponents.Proofs
