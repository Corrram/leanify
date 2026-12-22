import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Quotient functors preserve addition.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientArrowaddValues/article.tex --lean tests/GapQuotientArrowaddValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientArrowaddValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientArrowaddValues "article.tex" "fnv1a64:c8f4aaf46b059380" with GapQuotientArrowaddValues.vocabulary
