import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right lift along an identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightLiftIdentityUnitors/article.tex --lean tests/GapRightLiftIdentityUnitors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightLiftIdentityUnitors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightLiftIdentityUnitors "article.tex" "fnv1a64:072b972589a4af91" with GapRightLiftIdentityUnitors.vocabulary
