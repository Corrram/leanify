import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relations and functions on a quotient.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelationsAndDescents/article.tex --lean tests/GapRelationsAndDescents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelationsAndDescents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelationsAndDescents "article.tex" "fnv1a64:34a5b4d478db8436" with GapRelationsAndDescents.vocabulary
