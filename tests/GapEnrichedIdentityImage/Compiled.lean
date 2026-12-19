import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The enriched identity transported by a functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedIdentityImage/article.tex --lean tests/GapEnrichedIdentityImage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedIdentityImage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedIdentityImage "article.tex" "fnv1a64:ccad6b2aa4ed0667" with GapEnrichedIdentityImage.vocabulary
