import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverses of equivariant automorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionAutomorphisms/article.tex --lean tests/GapActionAutomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionAutomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionAutomorphisms "article.tex" "fnv1a64:ce19f1a409d7e8d8" with GapActionAutomorphisms.vocabulary
