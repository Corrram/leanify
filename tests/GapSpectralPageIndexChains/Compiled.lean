import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The four indices of a spectral page.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralPageIndexChains/article.tex --lean tests/GapSpectralPageIndexChains/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralPageIndexChains.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralPageIndexChains "article.tex" "fnv1a64:975f8819d23d929c" with GapSpectralPageIndexChains.vocabulary
