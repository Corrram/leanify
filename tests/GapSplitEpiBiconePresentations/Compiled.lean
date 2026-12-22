import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a split epimorphism from its kernel bicone.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplitEpiBiconePresentations/article.tex --lean tests/GapSplitEpiBiconePresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplitEpiBiconePresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplitEpiBiconePresentations "article.tex" "fnv1a64:bf6ce81c3a341b55" with GapSplitEpiBiconePresentations.vocabulary
