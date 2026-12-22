import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Corepresenting isomorphisms of Day convolution.
Regenerate the pin with

    lake exe leanify prepare tests/GapDayCorepresentingIsomorphisms/article.tex --lean tests/GapDayCorepresentingIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDayCorepresentingIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDayCorepresentingIsomorphisms "article.tex" "fnv1a64:a11adcdec1a8fa58" with GapDayCorepresentingIsomorphisms.vocabulary
