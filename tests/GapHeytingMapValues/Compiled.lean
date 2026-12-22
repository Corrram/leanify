import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Values of Heyting homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapHeytingMapValues/article.tex --lean tests/GapHeytingMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHeytingMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHeytingMapValues "article.tex" "fnv1a64:3c537d9611bdb93c" with GapHeytingMapValues.vocabulary
