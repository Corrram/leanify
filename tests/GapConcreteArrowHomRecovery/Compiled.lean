import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a concrete arrow from its bundled function.
Regenerate the pin with

    lake exe leanify prepare tests/GapConcreteArrowHomRecovery/article.tex --lean tests/GapConcreteArrowHomRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConcreteArrowHomRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConcreteArrowHomRecovery "article.tex" "fnv1a64:a02f7e95960001bd" with GapConcreteArrowHomRecovery.vocabulary
