import GapCartesianTensorComposition.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCartesianTensorComposition.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCartesianTensorComposition "article.tex" using GapCartesianTensorComposition.Proofs
