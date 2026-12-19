import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointed group arrangements.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointedArrangements/article.tex --lean tests/GapPointedArrangements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointedArrangements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointedArrangements "article.tex" "fnv1a64:0ed41f8e82db7626" with GapPointedArrangements.vocabulary
