import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection of a Beck cofork.
Regenerate the pin with

    lake exe leanify prepare tests/GapBeckCoforkStructureMaps/article.tex --lean tests/GapBeckCoforkStructureMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBeckCoforkStructureMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBeckCoforkStructureMaps "article.tex" "fnv1a64:482d7d0045fe1171" with GapBeckCoforkStructureMaps.vocabulary
