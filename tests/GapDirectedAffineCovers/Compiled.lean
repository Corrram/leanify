import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Directed affine covers.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectedAffineCovers/article.tex --lean tests/GapDirectedAffineCovers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectedAffineCovers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectedAffineCovers "article.tex" "fnv1a64:38f7e25482052cce" with GapDirectedAffineCovers.vocabulary
