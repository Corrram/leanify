import GapPointedBijections.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPointedBijections.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPointedBijections "article.tex" using GapPointedBijections.Proofs
