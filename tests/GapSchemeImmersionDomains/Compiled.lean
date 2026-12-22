import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Partial isomorphisms from dense open immersions.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeImmersionDomains/article.tex --lean tests/GapSchemeImmersionDomains/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeImmersionDomains.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeImmersionDomains "article.tex" "fnv1a64:a24c2a2939a565c0" with GapSchemeImmersionDomains.vocabulary
