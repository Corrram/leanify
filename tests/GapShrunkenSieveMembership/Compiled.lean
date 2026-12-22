import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Membership in a small Yoneda subfunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapShrunkenSieveMembership/article.tex --lean tests/GapShrunkenSieveMembership/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShrunkenSieveMembership.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShrunkenSieveMembership "article.tex" "fnv1a64:618c4196916d36ad" with GapShrunkenSieveMembership.vocabulary
