import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor and internal hom.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalHomCurrying/article.tex --lean tests/GapInternalHomCurrying/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalHomCurrying.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalHomCurrying "article.tex" "fnv1a64:dc73d38c464a9d68" with GapInternalHomCurrying.vocabulary
