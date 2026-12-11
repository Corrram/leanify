import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger about natural transformations between two functors of an article (`Let $\alpha\colon F\to G$ be a natural transformation.`, `a natural isomorphism`, the components `\alpha_X` and `\alpha(X)`, composites and identities of the category of functors, naturality) and the opposite of a functor (`F^{\mathrm{op}}`).
Regenerate the pin with

    lake exe leanify prepare tests/GapCatU4/article.tex --lean tests/GapCatU4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatU4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatU4 "article.tex" "fnv1a64:ce054a3ce8ecf35c" with GapCatU4.vocabulary
