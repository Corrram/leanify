import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Refinement of equivalence classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapNestedQuotientFibers/article.tex --lean tests/GapNestedQuotientFibers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNestedQuotientFibers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNestedQuotientFibers "article.tex" "fnv1a64:c29b7e74a57105c9" with GapNestedQuotientFibers.vocabulary
