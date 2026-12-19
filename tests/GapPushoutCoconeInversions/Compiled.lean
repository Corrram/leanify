import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing the legs of a pushout cocone.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutCoconeInversions/article.tex --lean tests/GapPushoutCoconeInversions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutCoconeInversions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutCoconeInversions "article.tex" "fnv1a64:96a526bd2eb17dad" with GapPushoutCoconeInversions.vocabulary
