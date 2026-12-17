import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Overlap components and homotopies.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverRefinements/article.tex --lean tests/GapHypercoverRefinements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverRefinements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverRefinements "article.tex" "fnv1a64:a0d874bb263c03e6" with GapHypercoverRefinements.vocabulary
