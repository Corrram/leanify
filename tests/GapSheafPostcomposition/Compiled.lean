import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition of sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafPostcomposition/article.tex --lean tests/GapSheafPostcomposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafPostcomposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafPostcomposition "article.tex" "fnv1a64:cfe31aa98d8d365b" with GapSheafPostcomposition.vocabulary
