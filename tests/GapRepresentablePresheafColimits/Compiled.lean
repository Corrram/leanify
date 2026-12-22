import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representable colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentablePresheafColimits/article.tex --lean tests/GapRepresentablePresheafColimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentablePresheafColimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentablePresheafColimits "article.tex" "fnv1a64:e2d7d43d1fad7157" with GapRepresentablePresheafColimits.vocabulary
