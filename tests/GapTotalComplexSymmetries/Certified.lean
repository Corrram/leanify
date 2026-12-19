import GapTotalComplexSymmetries.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTotalComplexSymmetries.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTotalComplexSymmetries "article.tex" using GapTotalComplexSymmetries.Proofs
