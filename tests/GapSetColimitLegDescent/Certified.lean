import GapSetColimitLegDescent.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSetColimitLegDescent.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSetColimitLegDescent "article.tex" using GapSetColimitLegDescent.Proofs
