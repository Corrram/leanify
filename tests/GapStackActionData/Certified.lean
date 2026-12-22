import GapStackActionData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStackActionData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStackActionData "article.tex" using GapStackActionData.Proofs
