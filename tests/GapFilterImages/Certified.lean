import GapFilterImages.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFilterImages.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFilterImages "article.tex" using GapFilterImages.Proofs
