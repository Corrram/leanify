import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Monoids internal to sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalSetMonoids/article.tex --lean tests/GapInternalSetMonoids/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalSetMonoids.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalSetMonoids "article.tex" "fnv1a64:44ca04d64f44e067" with GapInternalSetMonoids.vocabulary
