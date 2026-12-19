import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Quotient functors preserve negation.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientArrownegValues/article.tex --lean tests/GapQuotientArrownegValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientArrownegValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientArrownegValues "article.tex" "fnv1a64:8338009aaf43a4b5" with GapQuotientArrownegValues.vocabulary
