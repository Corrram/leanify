import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting a subobject twice.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubobjectRestrictionChains/article.tex --lean tests/GapSubobjectRestrictionChains/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubobjectRestrictionChains.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubobjectRestrictionChains "article.tex" "fnv1a64:621f042d876d23a7" with GapSubobjectRestrictionChains.vocabulary
