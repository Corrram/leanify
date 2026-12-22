import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A successor leg of an extended finite cofan.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedCofanSuccessors/article.tex --lean tests/GapExtendedCofanSuccessors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedCofanSuccessors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedCofanSuccessors "article.tex" "fnv1a64:74bc3ce7ce1e2ea9" with GapExtendedCofanSuccessors.vocabulary
