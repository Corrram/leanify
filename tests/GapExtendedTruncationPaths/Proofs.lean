import GapExtendedTruncationPaths.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapExtendedTruncationPaths.Proofs
open GapExtendedTruncationPaths Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S
  let _ := S.z
  let _ := S.s
  let _ := S.a
  let _ := S.p
  exact (S.t.eTruncLTι S.i).naturality S.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h S
  let _ := S.z
  let _ := S.s
  let _ := S.a
  let _ := S.p
  exact (S.t.eTruncGEπ S.i).naturality S.f⟩

end GapExtendedTruncationPaths.Proofs
