import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Connecting morphisms for complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomologyBoundaryMaps/article.tex --lean tests/GapHomologyBoundaryMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomologyBoundaryMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomologyBoundaryMaps "article.tex" "fnv1a64:c37565de7ee161e6" with GapHomologyBoundaryMaps.vocabulary
