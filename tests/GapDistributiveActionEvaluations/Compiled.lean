import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating distributive actions by automorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapDistributiveActionEvaluations/article.tex --lean tests/GapDistributiveActionEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDistributiveActionEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDistributiveActionEvaluations "article.tex" "fnv1a64:caf2f8732d166f20" with GapDistributiveActionEvaluations.vocabulary
