import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The overlap sieve of a refinement.
Regenerate the pin with

    lake exe leanify prepare tests/GapRefinedOverlapSieves/article.tex --lean tests/GapRefinedOverlapSieves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRefinedOverlapSieves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRefinedOverlapSieves "article.tex" "fnv1a64:e3c0d19bce8c4c84" with GapRefinedOverlapSieves.vocabulary
