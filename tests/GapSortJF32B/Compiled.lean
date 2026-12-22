import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about the categories of modules and algebras, changes of variables and projective spectra (agent JF, checkpoint 3): Homomorphisms as morphisms of the categories of additive groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF32B/article.tex --lean tests/GapSortJF32B/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF32B.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF32B "article.tex" "fnv1a64:d0a771b4219f288e" with GapSortJF32B.vocabulary
