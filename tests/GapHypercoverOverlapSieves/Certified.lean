import GapHypercoverOverlapSieves.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHypercoverOverlapSieves.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHypercoverOverlapSieves "article.tex" using GapHypercoverOverlapSieves.Proofs
