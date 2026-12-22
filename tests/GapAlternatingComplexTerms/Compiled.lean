import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Complexes with alternating differentials.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlternatingComplexTerms/article.tex --lean tests/GapAlternatingComplexTerms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlternatingComplexTerms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlternatingComplexTerms "article.tex" "fnv1a64:edc3fda55b8d6dcc" with GapAlternatingComplexTerms.vocabulary
