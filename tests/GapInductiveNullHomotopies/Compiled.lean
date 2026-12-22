import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Constructing a null homotopy by induction.
Regenerate the pin with

    lake exe leanify prepare tests/GapInductiveNullHomotopies/article.tex --lean tests/GapInductiveNullHomotopies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInductiveNullHomotopies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInductiveNullHomotopies "article.tex" "fnv1a64:678087f4549a7aed" with GapInductiveNullHomotopies.vocabulary
