import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Prepending an edge to a walk.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphWalkExtensions/article.tex --lean tests/GapGraphWalkExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphWalkExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphWalkExtensions "article.tex" "fnv1a64:934fab1beb09f5e2" with GapGraphWalkExtensions.vocabulary
