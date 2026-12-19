import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting exponent vectors.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonomialRepresentations/article.tex --lean tests/GapMonomialRepresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonomialRepresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonomialRepresentations "article.tex" "fnv1a64:69179ad8dc4ad71a" with GapMonomialRepresentations.vocabulary
