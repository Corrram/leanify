import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal subobject.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubobjectRepresentations/article.tex --lean tests/GapSubobjectRepresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubobjectRepresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubobjectRepresentations "article.tex" "fnv1a64:b0d3784380957d1a" with GapSubobjectRepresentations.vocabulary
