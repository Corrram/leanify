import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The polynomial action of an endomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialEndomorphismAction/article.tex --lean tests/GapPolynomialEndomorphismAction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialEndomorphismAction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialEndomorphismAction "article.tex" "fnv1a64:6a9a8840ed92c72d" with GapPolynomialEndomorphismAction.vocabulary
