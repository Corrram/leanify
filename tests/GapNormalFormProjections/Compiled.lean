import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Words in extensions and amalgams.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormalFormProjections/article.tex --lean tests/GapNormalFormProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormalFormProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormalFormProjections "article.tex" "fnv1a64:bc31f880942cc6bd" with GapNormalFormProjections.vocabulary
