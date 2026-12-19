import GapWalkEnumeration.Article

namespace GapWalkEnumeration.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, G, a, b, d, f, w⟩
  exact SimpleGraph.mem_finsetWalkLength_iff.mpr rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, G, a, b, d, f, w, n⟩
  exact SimpleGraph.mem_finsetWalkLengthLT_iff⟩

end GapWalkEnumeration.Proofs
