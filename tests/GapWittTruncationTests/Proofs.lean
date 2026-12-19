import GapWittTruncationTests.Article

namespace GapWittTruncationTests.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,m,h,x⟩
  exact TruncatedWittVector.truncate_wittVector_truncate h.down x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,x⟩
  exact TruncatedWittVector.truncateFun_out x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨n,f,i⟩
  rfl⟩

end GapWittTruncationTests.Proofs
