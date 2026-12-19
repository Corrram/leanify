import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an arrow between monomorphisms from the slice.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubobjectForgetfulRecovery/article.tex --lean tests/GapSubobjectForgetfulRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubobjectForgetfulRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubobjectForgetfulRecovery "article.tex" "fnv1a64:e10e56624084b840" with GapSubobjectForgetfulRecovery.vocabulary
