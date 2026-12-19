import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction to a member of a covering sieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapConcreteMatchingFamilyValues/article.tex --lean tests/GapConcreteMatchingFamilyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConcreteMatchingFamilyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConcreteMatchingFamilyValues "article.tex" "fnv1a64:fb477898316403a8" with GapConcreteMatchingFamilyValues.vocabulary
