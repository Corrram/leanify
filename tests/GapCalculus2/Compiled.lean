import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Meromorphic normal forms, slopes, continuously polynomial maps, line derivatives and symmetric second derivatives.
Regenerate the pin with

    lake exe leanify prepare tests/GapCalculus2/article.tex --lean tests/GapCalculus2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCalculus2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCalculus2 "article.tex" "fnv1a64:fe6868da3d12d82a" with GapCalculus2.vocabulary
