import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal correspondence of a cofork.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoforkUniversalValues/article.tex --lean tests/GapCoforkUniversalValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoforkUniversalValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoforkUniversalValues "article.tex" "fnv1a64:511dce75d4e2d82b" with GapCoforkUniversalValues.vocabulary
