import GapTreeRelabeling.Article

namespace GapTreeRelabeling.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, C, f, g, t⟩
  exact congrArg (fun u => (⟨C, u⟩ : TreeRelabelingResult)) (BinaryTree.comp_map f g t)⟩

end GapTreeRelabeling.Proofs
