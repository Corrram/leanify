import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generators of module sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineSheafPresentations/article.tex --lean tests/GapAffineSheafPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineSheafPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineSheafPresentations "article.tex" "fnv1a64:9da4c652537f9cd2" with GapAffineSheafPresentations.vocabulary
