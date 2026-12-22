import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Groups with complementary subgroups.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplementarySemidirectFactors/article.tex --lean tests/GapComplementarySemidirectFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplementarySemidirectFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplementarySemidirectFactors "article.tex" "fnv1a64:6dc0ca2349be11c2" with GapComplementarySemidirectFactors.vocabulary
