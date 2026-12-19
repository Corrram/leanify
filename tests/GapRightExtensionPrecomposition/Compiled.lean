import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a precomposed right extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExtensionPrecomposition/article.tex --lean tests/GapRightExtensionPrecomposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExtensionPrecomposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExtensionPrecomposition "article.tex" "fnv1a64:1917ed0ac53a4051" with GapRightExtensionPrecomposition.vocabulary
