import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering both sections from a glued section.
Regenerate the pin with

    lake exe leanify prepare tests/GapMayerVietorisGluingValues/article.tex --lean tests/GapMayerVietorisGluingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMayerVietorisGluingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMayerVietorisGluingValues "article.tex" "fnv1a64:d33241b917498da5" with GapMayerVietorisGluingValues.vocabulary
