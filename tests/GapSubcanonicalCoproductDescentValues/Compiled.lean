import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The coproduct in sheaves of a disjoint covering family.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubcanonicalCoproductDescentValues/article.tex --lean tests/GapSubcanonicalCoproductDescentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubcanonicalCoproductDescentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubcanonicalCoproductDescentValues "article.tex" "fnv1a64:798a90f4a715f9a4" with GapSubcanonicalCoproductDescentValues.vocabulary
