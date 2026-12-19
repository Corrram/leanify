import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localizers on opposite and arrow categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallLocalizers/article.tex --lean tests/GapSmallLocalizers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallLocalizers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallLocalizers "article.tex" "fnv1a64:1845f28dc41201e5" with GapSmallLocalizers.vocabulary
