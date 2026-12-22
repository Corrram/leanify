import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Image factorizations of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapConcreteModuleFactorizations/article.tex --lean tests/GapConcreteModuleFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConcreteModuleFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConcreteModuleFactorizations "article.tex" "fnv1a64:7593cd9203f7ad50" with GapConcreteModuleFactorizations.vocabulary
