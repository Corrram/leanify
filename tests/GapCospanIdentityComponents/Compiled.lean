import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Both identity comparisons act trivially on the legs.
Regenerate the pin with

    lake exe leanify prepare tests/GapCospanIdentityComponents/article.tex --lean tests/GapCospanIdentityComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCospanIdentityComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCospanIdentityComponents "article.tex" "fnv1a64:dd54a472a884a70b" with GapCospanIdentityComponents.vocabulary
