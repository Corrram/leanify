import GapMellinPairCorrections.Article

namespace GapMellinPairCorrections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨P,x,⟨h⟩⟩
  exact P.hf_modif_FE x h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨P,s,⟨h⟩,⟨k⟩⟩
  exact P.Λ₀_eq s⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨P,s⟩
  exact P.toStrongFEPair.functional_equation₀ s⟩

end GapMellinPairCorrections.Proofs
