import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The path quotient counit on objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapPathQuotientCounitValues/article.tex --lean tests/GapPathQuotientCounitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPathQuotientCounitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPathQuotientCounitValues "article.tex" "fnv1a64:a9cbeed63688b2ea" with GapPathQuotientCounitValues.vocabulary
