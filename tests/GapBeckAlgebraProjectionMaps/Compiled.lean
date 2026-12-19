import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The structure map in the free algebra presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapBeckAlgebraProjectionMaps/article.tex --lean tests/GapBeckAlgebraProjectionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBeckAlgebraProjectionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBeckAlgebraProjectionMaps "article.tex" "fnv1a64:d4a9e6438e5ef663" with GapBeckAlgebraProjectionMaps.vocabulary
