import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linear maps from free module presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafFreeAdjuncts/article.tex --lean tests/GapPresheafFreeAdjuncts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafFreeAdjuncts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafFreeAdjuncts "article.tex" "fnv1a64:989d69288ba4de51" with GapPresheafFreeAdjuncts.vocabulary
