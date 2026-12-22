import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Action on the objects of groupoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupoidObjectMapValues/article.tex --lean tests/GapGroupoidObjectMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupoidObjectMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupoidObjectMapValues "article.tex" "fnv1a64:5393e3ef644fc5d3" with GapGroupoidObjectMapValues.vocabulary
