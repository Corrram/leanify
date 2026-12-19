import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Refinement of quasi-compact covers.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuasiCompactRefinements/article.tex --lean tests/GapQuasiCompactRefinements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuasiCompactRefinements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuasiCompactRefinements "article.tex" "fnv1a64:1380fa01e34faee9" with GapQuasiCompactRefinements.vocabulary
