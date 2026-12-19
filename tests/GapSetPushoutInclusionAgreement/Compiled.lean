import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Agreement of the two inclusions in a quotient pushout.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetPushoutInclusionAgreement/article.tex --lean tests/GapSetPushoutInclusionAgreement/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetPushoutInclusionAgreement.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetPushoutInclusionAgreement "article.tex" "fnv1a64:a97d8db3461128d6" with GapSetPushoutInclusionAgreement.vocabulary
