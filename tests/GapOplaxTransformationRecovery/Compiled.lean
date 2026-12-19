import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Strong transformations and oplax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxTransformationRecovery/article.tex --lean tests/GapOplaxTransformationRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxTransformationRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxTransformationRecovery "article.tex" "fnv1a64:d2f328165aae5366" with GapOplaxTransformationRecovery.vocabulary
