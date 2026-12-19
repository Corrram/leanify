import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Splittings and coordinates of semidirect products.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemidirectFactors/article.tex --lean tests/GapSemidirectFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemidirectFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemidirectFactors "article.tex" "fnv1a64:39751f13d37bb95b" with GapSemidirectFactors.vocabulary
