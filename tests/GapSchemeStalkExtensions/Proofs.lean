import GapSchemeStalkExtensions.Article

namespace GapSchemeStalkExtensions.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,S,a,b,x,h,k,t,f,e⟩
  have := h.down
  have := k.down
  have := t.down
  exact ⟨Scheme.PartialMap.mem_domain_ofFromSpecStalk a b f e, Scheme.PartialMap.ofFromSpecStalk_comp a b f e⟩⟩

end GapSchemeStalkExtensions.Proofs
