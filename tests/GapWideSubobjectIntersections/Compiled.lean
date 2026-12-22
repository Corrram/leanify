import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inclusion of a wide intersection.
Regenerate the pin with

    lake exe leanify prepare tests/GapWideSubobjectIntersections/article.tex --lean tests/GapWideSubobjectIntersections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWideSubobjectIntersections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWideSubobjectIntersections "article.tex" "fnv1a64:a84b60f7928948c5" with GapWideSubobjectIntersections.vocabulary
