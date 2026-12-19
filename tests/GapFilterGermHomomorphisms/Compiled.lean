import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arithmetic of the germ map.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilterGermHomomorphisms/article.tex --lean tests/GapFilterGermHomomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilterGermHomomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilterGermHomomorphisms "article.tex" "fnv1a64:38fa206fa95e7c94" with GapFilterGermHomomorphisms.vocabulary
