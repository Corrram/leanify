import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Locally constant functions and condensed objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapCondensedSetLocalConstants/article.tex --lean tests/GapCondensedSetLocalConstants/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCondensedSetLocalConstants.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCondensedSetLocalConstants "article.tex" "fnv1a64:b2e24a4e7a477d21" with GapCondensedSetLocalConstants.vocabulary
