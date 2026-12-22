import GapFirstOrderSubstitutions.Article

namespace GapFirstOrderSubstitutions.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,t,f,v⟩
  let _ := s
  exact Term.realize_subst⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,n,s,φ,f,v,xs⟩
  let _ := s
  exact BoundedFormula.realize_subst⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,t⟩
  exact Term.substFunc_term t⟩

end GapFirstOrderSubstitutions.Proofs
