import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bifunctors on pairs of diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapPairedDiagrams/article.tex --lean tests/GapPairedDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPairedDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPairedDiagrams "article.tex" "fnv1a64:08f89d23ad42fb23" with GapPairedDiagrams.vocabulary
