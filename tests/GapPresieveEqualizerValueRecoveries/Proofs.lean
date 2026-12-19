import GapPresieveEqualizerValueRecoveries.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPresieveEqualizerValueRecoveries.Proofs
open GapPresieveEqualizerValueRecoveries Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.u
  let := S.a
  let := S.b
  exact (Presheaf.isSheafForIsSheafFor' S.P S.s S.X S.R).symm_apply_apply⟩

end GapPresieveEqualizerValueRecoveries.Proofs
