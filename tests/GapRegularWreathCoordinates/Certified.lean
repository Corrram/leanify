import GapRegularWreathCoordinates.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRegularWreathCoordinates.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRegularWreathCoordinates "article.tex" using GapRegularWreathCoordinates.Proofs
