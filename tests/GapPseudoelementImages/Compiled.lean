import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping pseudoelements through a composite.
Regenerate the pin with

    lake exe leanify prepare tests/GapPseudoelementImages/article.tex --lean tests/GapPseudoelementImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPseudoelementImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPseudoelementImages "article.tex" "fnv1a64:e5ed3f9062ec21db" with GapPseudoelementImages.vocabulary
