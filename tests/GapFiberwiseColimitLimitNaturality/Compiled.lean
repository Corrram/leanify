import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the fiberwise colimit and limit interchange.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberwiseColimitLimitNaturality/article.tex --lean tests/GapFiberwiseColimitLimitNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberwiseColimitLimitNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberwiseColimitLimitNaturality "article.tex" "fnv1a64:a0685aabcabe14d9" with GapFiberwiseColimitLimitNaturality.vocabulary
