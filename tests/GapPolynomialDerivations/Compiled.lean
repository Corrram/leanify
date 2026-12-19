import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Derivations determined by the variables.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialDerivations/article.tex --lean tests/GapPolynomialDerivations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialDerivations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialDerivations "article.tex" "fnv1a64:466e7566a1148ea2" with GapPolynomialDerivations.vocabulary
