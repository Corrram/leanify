import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Whiskering and the right triangle.
Regenerate the pin with

    lake exe leanify prepare tests/GapWhiskeredIsomorphisms/article.tex --lean tests/GapWhiskeredIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWhiskeredIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWhiskeredIsomorphisms "article.tex" "fnv1a64:2e17b01c122bef70" with GapWhiskeredIsomorphisms.vocabulary
