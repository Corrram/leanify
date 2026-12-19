import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The stabilizer quotient of a connected finite action.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteActionStabilizerValues/article.tex --lean tests/GapFiniteActionStabilizerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteActionStabilizerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteActionStabilizerValues "article.tex" "fnv1a64:af26f17d895015a7" with GapFiniteActionStabilizerValues.vocabulary
