import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representations of integral points.
Regenerate the pin with

    lake exe leanify prepare tests/GapConeIntegerRepresentations/article.tex --lean tests/GapConeIntegerRepresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConeIntegerRepresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConeIntegerRepresentations "article.tex" "fnv1a64:6e9b492d1a16b71b" with GapConeIntegerRepresentations.vocabulary
