import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity functors on module presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafIdentityImages/article.tex --lean tests/GapPresheafIdentityImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafIdentityImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafIdentityImages "article.tex" "fnv1a64:a634e2cdae773e94" with GapPresheafIdentityImages.vocabulary
