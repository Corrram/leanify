import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger skipped before and reopened by the audit of 2026-12-08: Lindelöf, sigma-compact, simply connected and totally separated subsets, the upper and the lower set topology, the column of a matrix, the graph of a map on a set, the region between two functions, Fibonacci numbers and Bézout coefficients at the integers, heights on product formula fields and number fields, eigenvalues of Hermitian matrices and symmetric maps, the conformal factor, the LDL decomposition; and the defects of the audit: the diagonal matrix of a family, analytic on a set, the supremum and the infimum of a subset of a complete lattice.
Regenerate the pin with

    lake exe leanify prepare tests/GapReopenedB4/article.tex --lean tests/GapReopenedB4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReopenedB4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article GapReopenedB4 "article.tex" "fnv1a64:6aac0e83ca32e73d" with GapReopenedB4.vocabulary
