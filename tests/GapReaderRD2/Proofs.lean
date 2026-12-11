import GapReaderRD2.Article

/-! # Proofs of the claims of `article.tex`

The claims test a reading (a notion whose arguments are joined by `and`, as the object of a
comparison, before `and` and the next clause); each proof uses the hypothesis it reads.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReaderRD2.Proofs
open GapReaderRD2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; simp_all⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; simp_all⟩

end GapReaderRD2.Proofs
