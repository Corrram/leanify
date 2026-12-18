import GapNormalFormProjections.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNormalFormProjections.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNormalFormProjections "article.tex" using GapNormalFormProjections.Proofs
