import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inversion by functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLargeTargets/article.tex --lean tests/GapLargeTargets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLargeTargets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLargeTargets "article.tex" "fnv1a64:03b20dab4a2dd7bf" with GapLargeTargets.vocabulary
