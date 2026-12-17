import GapProjectionValueData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapProjectionValueData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapProjectionValueData "article.tex" using GapProjectionValueData.Proofs
