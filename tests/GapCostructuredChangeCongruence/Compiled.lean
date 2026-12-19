import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left component of a costructured change isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredChangeCongruence/article.tex --lean tests/GapCostructuredChangeCongruence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredChangeCongruence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredChangeCongruence "article.tex" "fnv1a64:368103fd91a3b99d" with GapCostructuredChangeCongruence.vocabulary
