import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Directed families of nonunital star maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectedStarExtensions/article.tex --lean tests/GapDirectedStarExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectedStarExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectedStarExtensions "article.tex" "fnv1a64:212935b296c9eddc" with GapDirectedStarExtensions.vocabulary
