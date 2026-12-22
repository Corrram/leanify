import GapHopfComposites.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHopfComposites.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHopfComposites "article.tex" using GapHopfComposites.Proofs
