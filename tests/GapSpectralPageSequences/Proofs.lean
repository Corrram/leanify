import GapSpectralPageSequences.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpectralPageSequences.Proofs
open GapSpectralPageSequences Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S
  exact S.X.kernelSequenceE_exact S.a S.b S.c (S.b ≫ S.c) rfl S.n (S.n+1) (S.n+1+1) rfl rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h S
  exact S.X.cokernelSequenceE_exact S.a S.b S.c (S.a ≫ S.b) rfl S.n (S.n+1) (S.n+1+1) rfl rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c h S
  exact S.X.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact S.a S.b S.c (S.a ≫ S.b) (S.b ≫ S.c) rfl rfl S.n (S.n+1) (S.n+1+1) rfl rfl⟩

end GapSpectralPageSequences.Proofs
