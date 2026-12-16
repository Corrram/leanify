import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about the categories of modules and algebras, changes of variables and projective spectra (agent JF, checkpoint 3): Homomorphisms as morphisms of the categories of monoids, groups and rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF31C/article.tex --lean tests/GapSortJF31C/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF31C.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF31C "article.tex" "fnv1a64:2b5c676dbb7f6803" with GapSortJF31C.vocabulary
