import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The arrow of an identity equivalence in a bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryIdentityEquivalenceValues/article.tex --lean tests/GapBicategoryIdentityEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryIdentityEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryIdentityEquivalenceValues "article.tex" "fnv1a64:a68398b7584930d1" with GapBicategoryIdentityEquivalenceValues.vocabulary
