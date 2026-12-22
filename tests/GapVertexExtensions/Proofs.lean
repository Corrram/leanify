import GapVertexExtensions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapVertexExtensions.Proofs
open GapVertexExtensions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  exact ⟨CategoryTheory.WithInitial.inclLift A.2.1 A.2.2.π.app (fun _ _ f => A.2.2.w f)⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A
  exact ⟨CategoryTheory.WithTerminal.inclLift A.2.1 A.2.2.ι.app (fun _ _ f => A.2.2.w f)⟩⟩

end GapVertexExtensions.Proofs
