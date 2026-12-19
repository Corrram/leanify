import GapClassifierProjectionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapClassifierProjectionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapClassifierProjectionValues "article.tex" using GapClassifierProjectionValues.Proofs
