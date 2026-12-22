import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Partial and dependent vector operations.
Regenerate the pin with

    lake exe leanify prepare tests/GapVectorPartialMapping/article.tex --lean tests/GapVectorPartialMapping/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVectorPartialMapping.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVectorPartialMapping "article.tex" "fnv1a64:d4a0cfb82466640a" with GapVectorPartialMapping.vocabulary
