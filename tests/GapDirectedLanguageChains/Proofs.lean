import GapDirectedLanguageChains.Article

namespace GapDirectedLanguageChains.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,e,i,x⟩
  let _ := s
  exact DirectLimit.unify_sigma_mk_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,e,i,x⟩
  rfl⟩

end GapDirectedLanguageChains.Proofs
