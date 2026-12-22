import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstruction of sequential spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapSequentialRepresentations/article.tex --lean tests/GapSequentialRepresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSequentialRepresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSequentialRepresentations "article.tex" "fnv1a64:f4ce5b5b5c975b75" with GapSequentialRepresentations.vocabulary
