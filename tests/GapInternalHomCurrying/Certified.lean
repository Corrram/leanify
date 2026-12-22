import GapInternalHomCurrying.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInternalHomCurrying.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInternalHomCurrying "article.tex" using GapInternalHomCurrying.Proofs
