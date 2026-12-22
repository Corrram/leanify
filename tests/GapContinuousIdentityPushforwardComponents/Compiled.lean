import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pushforward along the identity of a site.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousIdentityPushforwardComponents/article.tex --lean tests/GapContinuousIdentityPushforwardComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousIdentityPushforwardComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousIdentityPushforwardComponents "article.tex" "fnv1a64:73a13ac4bcc7f9e9" with GapContinuousIdentityPushforwardComponents.vocabulary
