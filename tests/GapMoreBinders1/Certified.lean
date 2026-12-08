import GapMoreBinders1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMoreBinders1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMoreBinders1 "article.tex" using GapMoreBinders1.Proofs
