import GapYonedaSections.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapYonedaSections.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapYonedaSections "article.tex" using GapYonedaSections.Proofs
