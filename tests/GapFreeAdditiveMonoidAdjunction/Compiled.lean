import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free additive monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeAdditiveMonoidAdjunction/article.tex --lean tests/GapFreeAdditiveMonoidAdjunction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeAdditiveMonoidAdjunction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeAdditiveMonoidAdjunction "article.tex" "fnv1a64:71fc20bb7c3ea99b" with GapFreeAdditiveMonoidAdjunction.vocabulary
