import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Derivations from Lie gradings.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradingDerivationSums/article.tex --lean tests/GapGradingDerivationSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradingDerivationSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradingDerivationSums "article.tex" "fnv1a64:b1e0e1005fa394b2" with GapGradingDerivationSums.vocabulary
