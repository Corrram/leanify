import GapForgettingOrderEnumerations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapForgettingOrderEnumerations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapForgettingOrderEnumerations "article.tex" using GapForgettingOrderEnumerations.Proofs
