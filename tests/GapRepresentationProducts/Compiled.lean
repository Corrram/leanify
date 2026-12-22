import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and subrepresentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationProducts/article.tex --lean tests/GapRepresentationProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationProducts "article.tex" "fnv1a64:b1888977e7c4d822" with GapRepresentationProducts.vocabulary
