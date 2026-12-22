import GapKaehlerPresentations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapKaehlerPresentations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapKaehlerPresentations "article.tex" using GapKaehlerPresentations.Proofs
