import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Constructing complexes one term at a time.
Regenerate the pin with

    lake exe leanify prepare tests/GapRecursiveComplexTerms/article.tex --lean tests/GapRecursiveComplexTerms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRecursiveComplexTerms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRecursiveComplexTerms "article.tex" "fnv1a64:a2d4e5f6f5702716" with GapRecursiveComplexTerms.vocabulary
