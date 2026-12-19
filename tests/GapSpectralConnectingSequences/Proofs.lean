import GapSpectralConnectingSequences.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpectralConnectingSequences.Proofs
open GapSpectralConnectingSequences Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S
  exact S.X.sequenceΨ_exact S.a S.b S.c (S.a ≫ S.b) rfl (S.b ≫ S.c) rfl S.n (S.n+1) rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h S
  exact ⟨S.X.composableArrows₅_exact S.a S.b _ rfl S.n (S.n+1) rfl, S.X.composableArrows₅_exact S.b S.c _ rfl S.n (S.n+1) rfl⟩⟩

end GapSpectralConnectingSequences.Proofs
