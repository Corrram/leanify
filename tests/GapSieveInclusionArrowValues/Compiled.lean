import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The ordinary and lifted inclusions of sieve presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSieveInclusionArrowValues/article.tex --lean tests/GapSieveInclusionArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSieveInclusionArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSieveInclusionArrowValues "article.tex" "fnv1a64:7e7400601ceca880" with GapSieveInclusionArrowValues.vocabulary
