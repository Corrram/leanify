import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The square for an equivariant morphism and a monoid element.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionEquivarianceComponent/article.tex --lean tests/GapActionEquivarianceComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionEquivarianceComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionEquivarianceComponent "article.tex" "fnv1a64:5fe1b95b4b076c00" with GapActionEquivarianceComponent.vocabulary
