import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation under compatible maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapNonunitalRingCocones/article.tex --lean tests/GapNonunitalRingCocones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNonunitalRingCocones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNonunitalRingCocones "article.tex" "fnv1a64:6ddbe960a4a5aac4" with GapNonunitalRingCocones.vocabulary
