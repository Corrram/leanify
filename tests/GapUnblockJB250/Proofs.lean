import GapUnblockJB250.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB250.Proofs
open GapUnblockJB250 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro F
  let := F.cat
  let := F.dst
  let := F.pre
  let := F.tgt
  let := F.hc
  let := F.hd
  let := F.a
  let := F.b
  let := F.ad
  let := F.pr
  exact ⟨F.F.mapHomologicalComplexUpToQuasiIsoFactors F.c⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro F
  rfl⟩

end GapUnblockJB250.Proofs
