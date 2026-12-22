import GapDependentTupleComponents.Article

namespace GapDependentTupleComponents.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨l,f,i,h⟩
  exact List.TProd.elim_mk l f h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,l,v,h,c⟩
  exact List.TProd.mk_elim h c v⟩

end GapDependentTupleComponents.Proofs
