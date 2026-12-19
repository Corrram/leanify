import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cotangent maps in smooth presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmoothCotangentMaps/article.tex --lean tests/GapSmoothCotangentMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmoothCotangentMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmoothCotangentMaps "article.tex" "fnv1a64:715044a58337202c" with GapSmoothCotangentMaps.vocabulary
