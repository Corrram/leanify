import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing notation for group objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupNotation/article.tex --lean tests/GapGroupNotation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupNotation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupNotation "article.tex" "fnv1a64:d87c34ff0c4498fd" with GapGroupNotation.vocabulary
