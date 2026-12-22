import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Satisfaction of atomic formulas.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeRelationAtoms/article.tex --lean tests/GapFreeRelationAtoms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeRelationAtoms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeRelationAtoms "article.tex" "fnv1a64:408fb0a53b6ea913" with GapFreeRelationAtoms.vocabulary
