import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generator compatibility for standard étale presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapEtalePresentations/article.tex --lean tests/GapEtalePresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEtalePresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEtalePresentations "article.tex" "fnv1a64:409217cdc0a79315" with GapEtalePresentations.vocabulary
