import GapCostructuredArrowBaseChange.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCostructuredArrowBaseChange.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCostructuredArrowBaseChange "article.tex" using GapCostructuredArrowBaseChange.Proofs
