import GapCurriedProjectionMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCurriedProjectionMaps.Proofs
open GapCurriedProjectionMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c m h X Y
  exact CategoryTheory.toUnit_comp_curryRightUnitorHom⟩

end GapCurriedProjectionMaps.Proofs
