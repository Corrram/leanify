import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of products of localizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectrumLocalizationNaturality/article.tex --lean tests/GapSpectrumLocalizationNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectrumLocalizationNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectrumLocalizationNaturality "article.tex" "fnv1a64:5deba6ecbb3a06d9" with GapSpectrumLocalizationNaturality.vocabulary
