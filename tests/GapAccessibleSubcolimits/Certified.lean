import GapAccessibleSubcolimits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAccessibleSubcolimits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAccessibleSubcolimits "article.tex" using GapAccessibleSubcolimits.Proofs
