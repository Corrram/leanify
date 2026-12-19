import GapChosenBinaryAssociatorComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapChosenBinaryAssociatorComponents.Proofs
open GapChosenBinaryAssociatorComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  exact Limits.IsLimit.conePointUniqueUpToIso_hom_comp ((S.L S.X S.Y).isLimit.assoc (S.L S.Y S.Z).isLimit (S.L (S.L S.X S.Y).cone.pt S.Z).isLimit) (S.L S.X (S.L S.Y S.Z).cone.pt).isLimit ⟨Limits.WalkingPair.left⟩⟩

end GapChosenBinaryAssociatorComponents.Proofs
