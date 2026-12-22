import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Initial values of positive and bounded recursions.
Regenerate the pin with

    lake exe leanify prepare tests/GapPositiveRecursion/article.tex --lean tests/GapPositiveRecursion/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPositiveRecursion.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPositiveRecursion "article.tex" "fnv1a64:4c2aa2d598118f97" with GapPositiveRecursion.vocabulary
