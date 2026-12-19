import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying maps of ordered semiring equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedSemiringReductions/article.tex --lean tests/GapOrderedSemiringReductions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedSemiringReductions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedSemiringReductions "article.tex" "fnv1a64:98eac5f7871f20ca" with GapOrderedSemiringReductions.vocabulary
