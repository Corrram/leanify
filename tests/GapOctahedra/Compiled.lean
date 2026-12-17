import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Faces of octahedra.
Regenerate the pin with

    lake exe leanify prepare tests/GapOctahedra/article.tex --lean tests/GapOctahedra/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOctahedra.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOctahedra "article.tex" "fnv1a64:53cb721fb2c33b36" with GapOctahedra.vocabulary
