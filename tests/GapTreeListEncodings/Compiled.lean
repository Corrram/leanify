import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lists as well-founded trees and unordered pairs.
Regenerate the pin with

    lake exe leanify prepare tests/GapTreeListEncodings/article.tex --lean tests/GapTreeListEncodings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTreeListEncodings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTreeListEncodings "article.tex" "fnv1a64:e347d1756f70e3de" with GapTreeListEncodings.vocabulary
