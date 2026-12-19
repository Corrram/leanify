import GapFiberObjectProjectionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiberObjectProjectionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiberObjectProjectionValues "article.tex" using GapFiberObjectProjectionValues.Proofs
