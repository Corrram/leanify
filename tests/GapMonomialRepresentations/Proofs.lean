import GapMonomialRepresentations.Article

namespace GapMonomialRepresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro f
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨m,f⟩
  exact m.toWithBotSyn.symm_apply_apply f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨s,f,a⟩
  exact (Multiset.mapEquivAux s f).out.2 a⟩

end GapMonomialRepresentations.Proofs
