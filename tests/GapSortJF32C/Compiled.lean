import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about the categories of modules and algebras, changes of variables and projective spectra (agent JF, checkpoint 3): Homomorphisms as morphisms of the categories of additive groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF32C/article.tex --lean tests/GapSortJF32C/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF32C.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF32C "article.tex" "fnv1a64:245c9bef90b5c42b" with GapSortJF32C.vocabulary
