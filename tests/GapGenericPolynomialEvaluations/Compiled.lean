import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generic polynomials and points of affine space.
Regenerate the pin with

    lake exe leanify prepare tests/GapGenericPolynomialEvaluations/article.tex --lean tests/GapGenericPolynomialEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGenericPolynomialEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGenericPolynomialEvaluations "article.tex" "fnv1a64:40cbe7f82d80d19d" with GapGenericPolynomialEvaluations.vocabulary
