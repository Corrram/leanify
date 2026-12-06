import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`), segment C: classes of spaces as phrases of types (continuity of
operations, order and lattice topologies, properties of topological spaces, measurable structures
with operations).
Regenerate the pin with

    lake exe leanify prepare tests/GapSpaces/article.tex --lean tests/GapSpaces/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpaces.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpaces "article.tex" "fnv1a64:333d1d6bbfee1a52" with GapSpaces.vocabulary
