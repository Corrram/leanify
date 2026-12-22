import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The condensed adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapCondensedSetTriangles/article.tex --lean tests/GapCondensedSetTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCondensedSetTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCondensedSetTriangles "article.tex" "fnv1a64:ca4a9a3545ba113b" with GapCondensedSetTriangles.vocabulary
