import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of a shrunk sieve element.
Regenerate the pin with

    lake exe leanify prepare tests/GapShrunkSieveUnderlyingArrowValues/article.tex --lean tests/GapShrunkSieveUnderlyingArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShrunkSieveUnderlyingArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShrunkSieveUnderlyingArrowValues "article.tex" "fnv1a64:98f2c07ba5dd2467" with GapShrunkSieveUnderlyingArrowValues.vocabulary
