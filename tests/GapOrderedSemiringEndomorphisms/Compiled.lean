import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order preserving semiring endomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedSemiringEndomorphisms/article.tex --lean tests/GapOrderedSemiringEndomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedSemiringEndomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedSemiringEndomorphisms "article.tex" "fnv1a64:6c99ef511bc739b0" with GapOrderedSemiringEndomorphisms.vocabulary
