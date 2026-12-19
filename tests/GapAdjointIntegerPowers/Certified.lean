import GapAdjointIntegerPowers.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdjointIntegerPowers.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdjointIntegerPowers "article.tex" using GapAdjointIntegerPowers.Proofs
