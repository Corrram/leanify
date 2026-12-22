import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstruction from a table of prime exponents.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrimeExponentTables/article.tex --lean tests/GapPrimeExponentTables/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrimeExponentTables.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrimeExponentTables "article.tex" "fnv1a64:6a3e4798d2fec711" with GapPrimeExponentTables.vocabulary
