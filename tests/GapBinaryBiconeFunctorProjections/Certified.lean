import GapBinaryBiconeFunctorProjections.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBinaryBiconeFunctorProjections.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBinaryBiconeFunctorProjections "article.tex" using GapBinaryBiconeFunctorProjections.Proofs
