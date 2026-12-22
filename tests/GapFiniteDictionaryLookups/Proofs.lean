import GapFiniteDictionaryLookups.Article

namespace GapFiniteDictionaryLookups.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,d,l,a⟩
  exact AList.lookup_isSome⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,d,l,a⟩
  exact Finmap.lookup_isSome⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,d,l,a⟩
  rfl⟩

end GapFiniteDictionaryLookups.Proofs
