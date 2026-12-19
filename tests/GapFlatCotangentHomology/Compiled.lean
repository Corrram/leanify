import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Flat base change for cotangent homology.
Regenerate the pin with

    lake exe leanify prepare tests/GapFlatCotangentHomology/article.tex --lean tests/GapFlatCotangentHomology/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFlatCotangentHomology.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFlatCotangentHomology "article.tex" "fnv1a64:474d6815e7ec35e1" with GapFlatCotangentHomology.vocabulary
