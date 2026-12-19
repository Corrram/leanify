import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The fixed codomain of the pushout product comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutProductLeftIdentityComponents/article.tex --lean tests/GapPushoutProductLeftIdentityComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutProductLeftIdentityComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutProductLeftIdentityComponents "article.tex" "fnv1a64:f0e3f2fbe1d794cd" with GapPushoutProductLeftIdentityComponents.vocabulary
