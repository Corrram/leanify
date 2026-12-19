import GapZeroHypercoverIsoComponentValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapZeroHypercoverIsoComponentValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapZeroHypercoverIsoComponentValues "article.tex" using GapZeroHypercoverIsoComponentValues.Proofs
