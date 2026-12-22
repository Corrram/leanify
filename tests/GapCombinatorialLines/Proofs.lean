import GapCombinatorialLines.Article

namespace GapCombinatorialLines.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, I, J, l, r, a⟩
  exact congrArg (fun w => (⟨A, I ⊕ J, w⟩ : CombinatorialWord)) ((Combinatorics.Line.horizontal_apply l (r a) a).trans (Combinatorics.Line.prod_apply l r a).symm)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, I, J, l, r, a⟩
  exact congrArg (fun w => (⟨A, I ⊕ J, w⟩ : CombinatorialWord)) ((Combinatorics.Line.vertical_apply (l a) r a).trans (Combinatorics.Line.prod_apply l r a).symm)⟩

end GapCombinatorialLines.Proofs
