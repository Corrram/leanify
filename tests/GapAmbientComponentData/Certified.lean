import GapAmbientComponentData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAmbientComponentData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAmbientComponentData "article.tex" using GapAmbientComponentData.Proofs
