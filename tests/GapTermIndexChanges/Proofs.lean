import GapTermIndexChanges.Article

namespace GapTermIndexChanges.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,n,k,s,t,m,v⟩
  let _ := s
  exact Term.realize_liftAt⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,t⟩
  exact Term.constantsVarsEquiv.apply_symm_apply t⟩

end GapTermIndexChanges.Proofs
