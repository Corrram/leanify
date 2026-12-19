import GapRecursiveComplexTerms.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRecursiveComplexTerms.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRecursiveComplexTerms "article.tex" using GapRecursiveComplexTerms.Proofs
