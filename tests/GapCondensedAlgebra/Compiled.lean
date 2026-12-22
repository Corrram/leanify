import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Discrete condensed modules and free abelian groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapCondensedAlgebra/article.tex --lean tests/GapCondensedAlgebra/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCondensedAlgebra.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCondensedAlgebra "article.tex" "fnv1a64:c4790b11523e0d92" with GapCondensedAlgebra.vocabulary
