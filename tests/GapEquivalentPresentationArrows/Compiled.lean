import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalent presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivalentPresentationArrows/article.tex --lean tests/GapEquivalentPresentationArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivalentPresentationArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivalentPresentationArrows "article.tex" "fnv1a64:38cafe27f2ee86f7" with GapEquivalentPresentationArrows.vocabulary
