import GapBifunctorPullbackLeg.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBifunctorPullbackLeg.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBifunctorPullbackLeg "article.tex" using GapBifunctorPullbackLeg.Proofs
