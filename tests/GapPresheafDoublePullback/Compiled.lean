import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of presheaf pullbacks.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafDoublePullback/article.tex --lean tests/GapPresheafDoublePullback/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafDoublePullback.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafDoublePullback "article.tex" "fnv1a64:f2abbfa880815dfd" with GapPresheafDoublePullback.vocabulary
