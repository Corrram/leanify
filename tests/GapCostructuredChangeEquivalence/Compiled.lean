import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The object map under a change of costructured arrows by equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredChangeEquivalence/article.tex --lean tests/GapCostructuredChangeEquivalence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredChangeEquivalence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredChangeEquivalence "article.tex" "fnv1a64:40087b8d2bd7c94c" with GapCostructuredChangeEquivalence.vocabulary
