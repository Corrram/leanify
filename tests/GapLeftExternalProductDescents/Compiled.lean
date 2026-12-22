import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): External products and Kan extensions on the left.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExternalProductDescents/article.tex --lean tests/GapLeftExternalProductDescents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExternalProductDescents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExternalProductDescents "article.tex" "fnv1a64:3abf667105d470f0" with GapLeftExternalProductDescents.vocabulary
