import GapBinaryRootLookup.Article

namespace GapBinaryRootLookup.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,l,r,d⟩
  constructor
  · simp [BinaryTree.indexOf, cmpUsing]
  · rfl⟩

end GapBinaryRootLookup.Proofs
