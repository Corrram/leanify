import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Groups internal to types.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalGroupEquivalences/article.tex --lean tests/GapInternalGroupEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalGroupEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalGroupEquivalences "article.tex" "fnv1a64:3e9cb9ad7ab9690b" with GapInternalGroupEquivalences.vocabulary
