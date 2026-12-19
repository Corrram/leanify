import GapExtraFaces.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapExtraFaces.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapExtraFaces "article.tex" using GapExtraFaces.Proofs
