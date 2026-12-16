import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about the categories of modules and algebras, changes of variables and projective spectra (agent JF, checkpoint 3): Changes of variables of Weierstrass curves (1).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF40B/article.tex --lean tests/GapSortJF40B/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF40B.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF40B "article.tex" "fnv1a64:987d94169ba30c5e" with GapSortJF40B.vocabulary
