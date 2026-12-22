import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equality in a colimit of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitIdentifications/article.tex --lean tests/GapColimitIdentifications/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitIdentifications.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitIdentifications "article.tex" "fnv1a64:6d04d80ed98259e5" with GapColimitIdentifications.vocabulary
