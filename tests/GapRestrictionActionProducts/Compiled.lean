import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction along a composite of monoid homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictionActionProducts/article.tex --lean tests/GapRestrictionActionProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictionActionProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictionActionProducts "article.tex" "fnv1a64:36b95d585f8c119a" with GapRestrictionActionProducts.vocabulary
