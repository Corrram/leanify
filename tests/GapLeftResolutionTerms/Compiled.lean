import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The terms of a left resolution.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftResolutionTerms/article.tex --lean tests/GapLeftResolutionTerms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftResolutionTerms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftResolutionTerms "article.tex" "fnv1a64:294c2981171be21b" with GapLeftResolutionTerms.vocabulary
