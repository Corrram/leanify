import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through a universal left extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftKanExtensionTriangles/article.tex --lean tests/GapLeftKanExtensionTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftKanExtensionTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftKanExtensionTriangles "article.tex" "fnv1a64:b054bcb5028fa1f1" with GapLeftKanExtensionTriangles.vocabulary
