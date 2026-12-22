import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending Hahn embeddings.
Regenerate the pin with

    lake exe leanify prepare tests/GapHahnExtensions/article.tex --lean tests/GapHahnExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHahnExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHahnExtensions "article.tex" "fnv1a64:b5dfd9b34b26fa38" with GapHahnExtensions.vocabulary
