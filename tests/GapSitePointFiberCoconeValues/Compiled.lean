import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical comparison from the fiber cocone to itself.
Regenerate the pin with

    lake exe leanify prepare tests/GapSitePointFiberCoconeValues/article.tex --lean tests/GapSitePointFiberCoconeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSitePointFiberCoconeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSitePointFiberCoconeValues "article.tex" "fnv1a64:6b6c974daed2437f" with GapSitePointFiberCoconeValues.vocabulary
