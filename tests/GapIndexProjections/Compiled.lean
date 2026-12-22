import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Orders, root indices and continued fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexProjections/article.tex --lean tests/GapIndexProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexProjections "article.tex" "fnv1a64:98a208ec8d7b3ec0" with GapIndexProjections.vocabulary
