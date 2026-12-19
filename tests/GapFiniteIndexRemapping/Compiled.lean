import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite case analysis and remapping.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteIndexRemapping/article.tex --lean tests/GapFiniteIndexRemapping/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteIndexRemapping.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteIndexRemapping "article.tex" "fnv1a64:0dfe1684c0e43764" with GapFiniteIndexRemapping.vocabulary
