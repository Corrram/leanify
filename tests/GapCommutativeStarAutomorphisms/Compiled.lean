import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Star automorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutativeStarAutomorphisms/article.tex --lean tests/GapCommutativeStarAutomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutativeStarAutomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutativeStarAutomorphisms "article.tex" "fnv1a64:1f329e9771167607" with GapCommutativeStarAutomorphisms.vocabulary
