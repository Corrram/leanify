import GapMonoidCoproductRelations.Article

namespace GapMonoidCoproductRelations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.m
  exact congrArg (Sigma.mk D) ((Con.eq (conGen (Monoid.CoprodI.Rel D.M))).mpr (ConGen.Rel.of _ _ D.h))⟩

end GapMonoidCoproductRelations.Proofs
