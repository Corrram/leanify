import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of presheaf pushforwards.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafDoublePushforward/article.tex --lean tests/GapPresheafDoublePushforward/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafDoublePushforward.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafDoublePushforward "article.tex" "fnv1a64:95336fa1108cf2a4" with GapPresheafDoublePushforward.vocabulary
