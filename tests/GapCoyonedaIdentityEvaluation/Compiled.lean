import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a corepresentable transformation at the identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoyonedaIdentityEvaluation/article.tex --lean tests/GapCoyonedaIdentityEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoyonedaIdentityEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoyonedaIdentityEvaluation "article.tex" "fnv1a64:855cdd2fee748ee5" with GapCoyonedaIdentityEvaluation.vocabulary
