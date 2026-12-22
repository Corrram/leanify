import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Null homotopies involving acyclic complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapAcyclicNullHomotopies/article.tex --lean tests/GapAcyclicNullHomotopies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAcyclicNullHomotopies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAcyclicNullHomotopies "article.tex" "fnv1a64:ddf8c973e833cb4c" with GapAcyclicNullHomotopies.vocabulary
