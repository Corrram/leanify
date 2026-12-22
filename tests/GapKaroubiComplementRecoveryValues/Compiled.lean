import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The decomposition into a Karoubi object and its complement.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiComplementRecoveryValues/article.tex --lean tests/GapKaroubiComplementRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiComplementRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiComplementRecoveryValues "article.tex" "fnv1a64:dda5b7ec4ab65acc" with GapKaroubiComplementRecoveryValues.vocabulary
