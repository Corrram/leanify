import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing forks and coforks.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularPresentations/article.tex --lean tests/GapRegularPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularPresentations "article.tex" "fnv1a64:1ef7c28169941f0e" with GapRegularPresentations.vocabulary
