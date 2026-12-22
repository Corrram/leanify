import GapFiniteAdeleImages.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiniteAdeleImages.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiniteAdeleImages "article.tex" using GapFiniteAdeleImages.Proofs
