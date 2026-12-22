import GapFreeAlgebraWordReversal.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFreeAlgebraWordReversal.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFreeAlgebraWordReversal "article.tex" using GapFreeAlgebraWordReversal.Proofs
