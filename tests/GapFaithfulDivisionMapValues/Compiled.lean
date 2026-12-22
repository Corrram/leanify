import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The arrow map for division by a faithful functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapFaithfulDivisionMapValues/article.tex --lean tests/GapFaithfulDivisionMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFaithfulDivisionMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFaithfulDivisionMapValues "article.tex" "fnv1a64:86f9a131739410ca" with GapFaithfulDivisionMapValues.vocabulary
