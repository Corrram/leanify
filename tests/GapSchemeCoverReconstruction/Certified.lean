import GapSchemeCoverReconstruction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSchemeCoverReconstruction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSchemeCoverReconstruction "article.tex" using GapSchemeCoverReconstruction.Proofs
