import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Action of the automorphism group equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapFullyFaithfulAutEvaluation/article.tex --lean tests/GapFullyFaithfulAutEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFullyFaithfulAutEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFullyFaithfulAutEvaluation "article.tex" "fnv1a64:ef2677e50cd2004f" with GapFullyFaithfulAutEvaluation.vocabulary
