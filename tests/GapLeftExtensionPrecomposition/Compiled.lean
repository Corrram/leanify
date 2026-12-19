import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a precomposed left extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionPrecomposition/article.tex --lean tests/GapLeftExtensionPrecomposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionPrecomposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionPrecomposition "article.tex" "fnv1a64:14723318c2c68287" with GapLeftExtensionPrecomposition.vocabulary
