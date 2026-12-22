import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A point of projective spectrum avoids the irrelevant ideal.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveSpectrumExclusion/article.tex --lean tests/GapProjectiveSpectrumExclusion/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveSpectrumExclusion.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveSpectrumExclusion "article.tex" "fnv1a64:098ec7f423aead27" with GapProjectiveSpectrumExclusion.vocabulary
