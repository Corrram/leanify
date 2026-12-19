import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Morphisms of internal modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapModArrowReconstructions/article.tex --lean tests/GapModArrowReconstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModArrowReconstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModArrowReconstructions "article.tex" "fnv1a64:510c5279c1332c9b" with GapModArrowReconstructions.vocabulary
