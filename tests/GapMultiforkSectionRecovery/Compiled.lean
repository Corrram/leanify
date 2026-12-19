import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a multifork point from its section.
Regenerate the pin with

    lake exe leanify prepare tests/GapMultiforkSectionRecovery/article.tex --lean tests/GapMultiforkSectionRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMultiforkSectionRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMultiforkSectionRecovery "article.tex" "fnv1a64:b5866a5dcb95858e" with GapMultiforkSectionRecovery.vocabulary
