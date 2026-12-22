import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The Chinese remainder isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapChineseRemainderIsomorphisms/article.tex --lean tests/GapChineseRemainderIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChineseRemainderIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChineseRemainderIsomorphisms "article.tex" "fnv1a64:852070b51928660e" with GapChineseRemainderIsomorphisms.vocabulary
