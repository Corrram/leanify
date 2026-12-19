import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The injections of a dependent sum.
Regenerate the pin with

    lake exe leanify prepare tests/GapSigmaCofanInjections/article.tex --lean tests/GapSigmaCofanInjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSigmaCofanInjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSigmaCofanInjections "article.tex" "fnv1a64:4de79b20c21cc648" with GapSigmaCofanInjections.vocabulary
