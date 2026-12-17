import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representatives and injections.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetCofans/article.tex --lean tests/GapSetCofans/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetCofans.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetCofans "article.tex" "fnv1a64:8ba2099f63fc65aa" with GapSetCofans.vocabulary
