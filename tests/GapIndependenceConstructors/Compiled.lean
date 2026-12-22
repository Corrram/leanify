import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Matroids specified by independence.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndependenceConstructors/article.tex --lean tests/GapIndependenceConstructors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndependenceConstructors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndependenceConstructors "article.tex" "fnv1a64:a7fb816ba44d13db" with GapIndependenceConstructors.vocabulary
