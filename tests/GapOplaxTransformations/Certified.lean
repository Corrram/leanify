import GapOplaxTransformations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOplaxTransformations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOplaxTransformations "article.tex" using GapOplaxTransformations.Proofs
