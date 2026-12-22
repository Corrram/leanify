import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects of walking multicospans and multispans.
Regenerate the pin with

    lake exe leanify prepare tests/GapWalkingDiagrams/article.tex --lean tests/GapWalkingDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWalkingDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWalkingDiagrams "article.tex" "fnv1a64:176bf89657b1820c" with GapWalkingDiagrams.vocabulary
