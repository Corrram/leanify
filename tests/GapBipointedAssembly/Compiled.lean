import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A map preserving two designated points.
Regenerate the pin with

    lake exe leanify prepare tests/GapBipointedAssembly/article.tex --lean tests/GapBipointedAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBipointedAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBipointedAssembly "article.tex" "fnv1a64:a78980b2118470eb" with GapBipointedAssembly.vocabulary
