import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lowering an encodable type.
Regenerate the pin with

    lake exe leanify prepare tests/GapLoweredEncodings/article.tex --lean tests/GapLoweredEncodings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLoweredEncodings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLoweredEncodings "article.tex" "fnv1a64:c304727ca7ba83ee" with GapLoweredEncodings.vocabulary
