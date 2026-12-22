import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal arrow of the sheafified colimit.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafifiedColimitRecovery/article.tex --lean tests/GapSheafifiedColimitRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafifiedColimitRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafifiedColimitRecovery "article.tex" "fnv1a64:412ad933dfdf4283" with GapSheafifiedColimitRecovery.vocabulary
