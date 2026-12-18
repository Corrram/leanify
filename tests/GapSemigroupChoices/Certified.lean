import GapSemigroupChoices.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSemigroupChoices.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSemigroupChoices "article.tex" using GapSemigroupChoices.Proofs
