import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Switching finite support functions on a subset.
Regenerate the pin with

    lake exe leanify prepare tests/GapSparseSplicing/article.tex --lean tests/GapSparseSplicing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSparseSplicing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSparseSplicing "article.tex" "fnv1a64:d27d607f33b83b27" with GapSparseSplicing.vocabulary
