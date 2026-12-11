import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Partitions, algebras of sets, compact systems, generated sigma-algebras, topologies and filters, systems of a space.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetSystems/article.tex --lean tests/GapSetSystems/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetSystems.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetSystems "article.tex" "fnv1a64:69cbdd7e3921c501" with GapSetSystems.vocabulary
