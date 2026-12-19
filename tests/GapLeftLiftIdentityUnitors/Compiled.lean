import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left lift along an identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLiftIdentityUnitors/article.tex --lean tests/GapLeftLiftIdentityUnitors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLiftIdentityUnitors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLiftIdentityUnitors "article.tex" "fnv1a64:45284e2d38545744" with GapLeftLiftIdentityUnitors.vocabulary
