import GapFields.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFields.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFields "article.tex" using GapFields.Proofs
