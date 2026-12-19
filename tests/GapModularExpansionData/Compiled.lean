import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fourier expansions and cusp forms.
Regenerate the pin with

    lake exe leanify prepare tests/GapModularExpansionData/article.tex --lean tests/GapModularExpansionData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModularExpansionData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModularExpansionData "article.tex" "fnv1a64:1ab02b60b51d6e0e" with GapModularExpansionData.vocabulary
