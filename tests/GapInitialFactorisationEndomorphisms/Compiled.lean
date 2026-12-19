import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The endomorphism of the initial factorisation.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialFactorisationEndomorphisms/article.tex --lean tests/GapInitialFactorisationEndomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialFactorisationEndomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialFactorisationEndomorphisms "article.tex" "fnv1a64:3c66f9dd0d1c140e" with GapInitialFactorisationEndomorphisms.vocabulary
